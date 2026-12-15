-- Prove2me | Definitions.hex_ed.hex_dc.Def_NCTBatch105
-- name    : NCTBatch105
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:09.428905+00:00
-- url     : https://prove2.me/theorems/eddcf7ff-d2e5-5d32-bb4c-a056d169987c
-- title:
--   Extraction of a maximally entangled pair by a swap
-- statement:
--   The swap operator compares the original strategy with one on explicit registers. Two compatible averages over the Pauli observables yield a state estimate for the extracted maximally entangled pair.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/CLExplicitTransport.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.SwapUnitary, MIPRE.Background.QLD.SwapState, MIPRE.Background.QLD.CLPresentation, MIPRE.Background.QLD.CLBinary, MIPRE.Background.QLD.CLExplicitSeed.

import Definitions.hex_d9.hex_3e.Def_NCTBatch084
import Definitions.hex_b3.hex_7c.Def_NCTBatch075
import Definitions.hex_88.hex_b6.Def_NCTBatch088
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_10.hex_2a.Def_NCTBatch077
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_69.hex_43.Def_NCTBatch096

/- MIPRE.Background.QLD.SwapUnitary -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The swap unitary, and why two twirls force an EPR pair

Blueprint `lem:qld-swap`, the part of it that is **exact**, together with the elementary estimate
that turns the exact part into the closeness statement.

The appendix builds, out of the simultaneous pair measurement `S`, a *local unitary*

`V = sum_{(g_X, g_Z)} S_{g_X,g_Z}  (x)  tau^X(cd g_Z) tau^Z(cd g_X)`

and shows that conjugation by it carries each exact Pauli observable `wTilde` of
`MIPRE/Background/QLD/ExactPauli.lean` to a *bare* Weyl operator on the ancilla,
`V W~^e(u) V^dagger = Id (x) tau^W(e . u)`. Both statements are identities, and both are here
(`swapU_mul_conjTranspose`, `swapU_conj_wTilde_X`, `swapU_conj_wTilde_Z`).

## Over a `⋆`-algebra

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`): as in `ExactPauli.lean`, the
pair measurement is a projective measurement `S : G × G → R` in any `⋆`-algebra `R` (in use, a
player's algebra of a model), and `sum_p S_p (x) T_p` is the `F_q^n × F_q^n` matrix over `R`
`sum_p smulKron (S p) (T p)`, the register outer; `(x)` is `smulKron`, the adjoint `star`, and
`Id (x) B` is `smulKron 1 B`. So the swap unitary is a unitary element of the matrix algebra over
the player's algebra, `V V^* = V^* V = 1` proved both ways by the same algebra, with no finite
dimension anywhere. The ancilla-side factors (`uOf`, the twirls, `eprProj`) are matrices of
scalars on the finite register and are unchanged, and so are the three inner-product estimates at
the end, which were already stated in any inner product space. The matrix statements of the
earlier version are the instances `R = Matrix dA dA ℂ`, up to the register-outer layout of
`smulKron`.

## The algebra of `sTensor`

Every operator in sight has the shape `sum_p S_p (x) T_p` for a family `T` on the ancilla. Because
`S` is projective, these compose factorwise (`sTensor_mul`), so the whole calculation is arithmetic
in `T` and the projectivity of `S` is used once, in that one lemma. Unitarity of `V` and the
conjugation identity are then two lines each.

## The two twirls

The estimate rests on an identity about the Weyl system alone, with no measurement in it:

`twirl_mul_twirl`:  `(E_u tau^X(u) (x) tau^X(u)) * (E_v tau^Z(v) (x) tau^Z(v)) = |EPR_q><EPR_q|` .

The paper reaches it through an iterated tensor product over the `M` qudits. In this
repository `(C^q)^{(x) M}` is *one* matrix algebra indexed by `F_q^M`
(`MIPRE/Foundations/Weyl.lean` explains why), so the identity is a single entry computation: the
`v`-average kills every off-diagonal pair of column indices by the cancellation lemma, and the
`u`-average then leaves exactly the diagonal pair of row indices.

## The repaired arithmetic

`re_inner_ge_of_two_close` is the last step, and it is where the pinned paper carried an error that
the verification campaign repaired: the earlier text bounded `||(H_W - Id) v||` by `delta_S` where
the display above it gives `delta_S` for the *square*, and compared a squared triangle inequality
with `2 sqrt(delta_S)` where the bound on the square is `4 delta_S`. The conclusion
`O(sqrt(delta_S))` is unchanged; only the constants move, and the chain below is the corrected one:
from `Re<theta, H_W theta> >= 1 - delta/2` for both `W` one gets
`Re<H_X theta, H_Z theta> >= 1 - 2 sqrt(delta) - 2 delta`.

The case split in its proof is not in the paper and is not a repair --- it is what a statement
with no implicit "for small enough `delta`" needs: for `delta > 1` the first chain's
`1 - sqrt(delta)` is negative and squaring it reverses, so that range is handled by the trivial
bound `Re<x,y> >= -2 delta`, which is already stronger there.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

set_option linter.unusedSectionVars false

/-! ## Operators block-diagonal along a pair measurement -/

/-- `sum_p S_p (x) T_p`: an ancilla-side family `T` read along the outcomes of `S`. The swap
unitary, the exact Pauli observables and the identity are all of this shape. -/
def sTensor (S : G × G → R) (T : G × G → Matrix (n → F) (n → F) ℂ) :
    Matrix (n → F) (n → F) R :=
  ∑ p, smulKron (S p) (T p)

/-- **The composition law.** Projectivity of `S` makes these operators multiply factorwise: the
cross terms `S_p S_q` with `p != q` vanish. This is the only place projectivity is used. -/
theorem sTensor_mul {S : G × G → R} (hS : IsPVMIn S)
    (T T' : G × G → Matrix (n → F) (n → F) ℂ) :
    sTensor S T * sTensor S T' = sTensor S fun p => T p * T' p := by
  classical
  rw [sTensor, sTensor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single p (fun q _ hq => ?_) fun hmem =>
    absurd (Finset.mem_univ p) hmem]
  · rw [smulKron_mul, hS.idem]
  · rw [smulKron_mul, hS.orthogonal hq.symm, smulKron_zero_left]

/-- The constant family at the identity gives the identity. -/
theorem sTensor_one {S : G × G → R} (hS : IsPVMIn S) :
    sTensor S (fun _ => (1 : Matrix (n → F) (n → F) ℂ)) = 1 := by
  show (∑ p, smulKron (S p) (1 : Matrix (n → F) (n → F) ℂ)) = 1
  rw [← sum_kron, hS.sum_eq_one, smulKron_one_one]

/-- Adjoints are taken factorwise. -/
theorem sTensor_conjTranspose [StarModule ℂ R] {S : G × G → R} (hS : IsPVMIn S)
    (T : G × G → Matrix (n → F) (n → F) ℂ) :
    star (sTensor S T) = sTensor S fun p => (T p)ᴴ := by
  rw [sTensor, sTensor, star_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [star_smulKron, hS.star_eq]

/-- **The exact Pauli observable is of this shape**, with the signed constant family: this is
`wTilde_eq` rewritten so that `sTensor_mul` applies to it. -/
theorem wTilde_eq_sTensor (S : G × G → R) (pi : G × G → G) (cd : G → (n → F))
    (w : (n → F) → Matrix (n → F) (n → F) ℂ) (e : F) (u : n → F) :
    wTilde S pi cd w e u = sTensor S fun p => sgn (cdPhase pi cd e u p) • w (e • u) := by
  rw [wTilde_eq, sTensor, pvmObs, sum_kron]
  exact Finset.sum_congr rfl fun p _ => by rw [smulKron_smul_left, smulKron_smul_right]

/-! ## The swap unitary -/

/-- The ancilla-side factor of the swap unitary at one outcome: `tau^X(cd g_Z) tau^Z(cd g_X)`.
Note the crossing --- the argument of the `X`-type operator is the `Z`-side polynomial. -/
def uOf (cd : G → (n → F)) (p : G × G) : Matrix (n → F) (n → F) ℂ :=
  wX (cd p.2) * wZ (cd p.1)

/-- **The swap unitary** of the appendix's isometry construction. -/
def swapU (S : G × G → R) (cd : G → (n → F)) : Matrix (n → F) (n → F) R :=
  sTensor S (uOf cd)

theorem uOf_conjTranspose (cd : G → (n → F)) (p : G × G) :
    (uOf cd p)ᴴ = wZ (cd p.1) * wX (cd p.2) := by
  rw [uOf, Matrix.conjTranspose_mul, wX_conjTranspose, wZ_conjTranspose]

theorem uOf_mul_conjTranspose (cd : G → (n → F)) (p : G × G) :
    uOf cd p * (uOf cd p)ᴴ = 1 := by
  rw [uOf_conjTranspose, uOf]
  calc wX (cd p.2) * wZ (cd p.1) * (wZ (cd p.1) * wX (cd p.2))
      = wX (cd p.2) * (wZ (cd p.1) * wZ (cd p.1)) * wX (cd p.2) := by noncomm_ring
    _ = 1 := by
        rw [wZ_mul_wZ, add_self_vec, wZ_zero, Matrix.mul_one, wX_mul_wX, add_self_vec, wX_zero]

theorem uOf_conjTranspose_mul (cd : G → (n → F)) (p : G × G) :
    (uOf cd p)ᴴ * uOf cd p = 1 := by
  rw [uOf_conjTranspose, uOf]
  calc wZ (cd p.1) * wX (cd p.2) * (wX (cd p.2) * wZ (cd p.1))
      = wZ (cd p.1) * (wX (cd p.2) * wX (cd p.2)) * wZ (cd p.1) := by noncomm_ring
    _ = 1 := by
        rw [wX_mul_wX, add_self_vec, wX_zero, Matrix.mul_one, wZ_mul_wZ, add_self_vec, wZ_zero]

variable {S : G × G → R} {cd : G → (n → F)}

/-- **The swap map is unitary.** -/
theorem swapU_mul_conjTranspose [StarModule ℂ R] (hS : IsPVMIn S) :
    swapU S cd * star (swapU S cd) = 1 := by
  rw [swapU, sTensor_conjTranspose hS, sTensor_mul hS,
    show (fun p => uOf cd p * (uOf cd p)ᴴ) = fun _ => (1 : Matrix (n → F) (n → F) ℂ) from
      funext fun p => uOf_mul_conjTranspose cd p,
    sTensor_one hS]

theorem swapU_conjTranspose_mul [StarModule ℂ R] (hS : IsPVMIn S) :
    star (swapU S cd) * swapU S cd = 1 := by
  rw [swapU, sTensor_conjTranspose hS, sTensor_mul hS,
    show (fun p => (uOf cd p)ᴴ * uOf cd p) = fun _ => (1 : Matrix (n → F) (n → F) ℂ) from
      funext fun p => uOf_conjTranspose_mul cd p,
    sTensor_one hS]

/-! ### Conjugating a Weyl operator by the ancilla factor

Two instances of the twisted commutation relation, in the only form the conjugation needs. -/

/-- `(tau^X(x) tau^Z(z)) tau^X(a) (tau^X(x) tau^Z(z))^dagger = (-1)^{tr(a . z)} tau^X(a)`. -/
theorem uOf_conj_wX (cd : G → (n → F)) (p : G × G) (a : n → F) :
    uOf cd p * wX a * (uOf cd p)ᴴ = sgn (trDot a (cd p.1)) • wX a := by
  have hzx : wZ (cd p.1) * wX a = sgn (trDot a (cd p.1)) • (wX a * wZ (cd p.1)) := by
    rw [wX_mul_wZ, smul_smul, sgn_mul_self, one_smul]
  rw [uOf_conjTranspose, uOf]
  calc wX (cd p.2) * wZ (cd p.1) * wX a * (wZ (cd p.1) * wX (cd p.2))
      = wX (cd p.2) * ((wZ (cd p.1) * wX a) * wZ (cd p.1)) * wX (cd p.2) := by noncomm_ring
    _ = sgn (trDot a (cd p.1)) • wX a := by
        rw [hzx, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          show wX a * wZ (cd p.1) * wZ (cd p.1) = wX a from by
            rw [mul_assoc, wZ_mul_wZ, add_self_vec, wZ_zero, Matrix.mul_one],
          wX_mul_wX, wX_mul_wX]
        congr 1
        rw [add_comm (cd p.2) a, add_assoc, add_self_vec, add_zero]

/-- `(tau^X(x) tau^Z(z)) tau^Z(b) (tau^X(x) tau^Z(z))^dagger = (-1)^{tr(x . b)} tau^Z(b)`. -/
theorem uOf_conj_wZ (cd : G → (n → F)) (p : G × G) (b : n → F) :
    uOf cd p * wZ b * (uOf cd p)ᴴ = sgn (trDot (cd p.2) b) • wZ b := by
  rw [uOf_conjTranspose, uOf]
  calc wX (cd p.2) * wZ (cd p.1) * wZ b * (wZ (cd p.1) * wX (cd p.2))
      = wX (cd p.2) * (wZ (cd p.1) * wZ b * wZ (cd p.1)) * wX (cd p.2) := by noncomm_ring
    _ = wX (cd p.2) * wZ b * wX (cd p.2) := by
        rw [wZ_mul_wZ, wZ_mul_wZ, show cd p.1 + b + cd p.1 = b from by
          rw [add_comm (cd p.1) b, add_assoc, add_self_vec, add_zero]]
    _ = sgn (trDot (cd p.2) b) • wZ b := by
        rw [wX_mul_wZ, Matrix.smul_mul, show wZ b * wX (cd p.2) * wX (cd p.2) = wZ b from by
          rw [mul_assoc, wX_mul_wX, add_self_vec, wX_zero, Matrix.mul_one]]

/-! ### The conjugation identity -/

/-- **Conjugation by the swap unitary strips the measurement off the observable.** For a family
whose ancilla factor conjugates to itself up to the very sign the first factor carries, the two
signs cancel and only the bare ancilla operator survives:
`V W~^e(u) V^dagger = Id (x) tau^W(e . u)`. -/
theorem swapU_conj_of_sign [StarModule ℂ R] (hS : IsPVMIn S) {phi : G × G → ZMod 2}
    {B : Matrix (n → F) (n → F) ℂ} (hB : ∀ p, uOf cd p * B * (uOf cd p)ᴴ = sgn (phi p) • B) :
    swapU S cd * sTensor S (fun p => sgn (phi p) • B) * star (swapU S cd) = smulKron 1 B := by
  rw [swapU, sTensor_mul hS, sTensor_conjTranspose hS, sTensor_mul hS]
  rw [show (fun p => uOf cd p * (sgn (phi p) • B) * (uOf cd p)ᴴ) = fun _ => B from
    funext fun p => by
      rw [Matrix.mul_smul, Matrix.smul_mul, hB p, smul_smul, sgn_mul_self, one_smul]]
  show (∑ p, smulKron (S p) B) = smulKron 1 B
  rw [← sum_kron, hS.sum_eq_one]

/-- **The `X`-side conjugation identity.** -/
theorem swapU_conj_wTilde_X [StarModule ℂ R] (hS : IsPVMIn S) (e : F) (u : n → F) :
    swapU S cd * wTilde S Prod.fst cd wX e u * star (swapU S cd) = smulKron 1 (wX (e • u)) := by
  rw [wTilde_eq_sTensor]
  refine swapU_conj_of_sign hS fun p => ?_
  rw [uOf_conj_wX, cdPhase, trDot_smul, dotF_comm]

/-- **The `Z`-side conjugation identity.** -/
theorem swapU_conj_wTilde_Z [StarModule ℂ R] (hS : IsPVMIn S) (e : F) (u : n → F) :
    swapU S cd * wTilde S Prod.snd cd wZ e u * star (swapU S cd) = smulKron 1 (wZ (e • u)) := by
  rw [wTilde_eq_sTensor]
  refine swapU_conj_of_sign hS fun p => ?_
  rw [uOf_conj_wZ, cdPhase, trDot_smul_right]

/-! ## The two twirls, and the maximally entangled state -/

/-- The rank-one projector onto the maximally entangled state of the two ancilla halves. The
generalized Paulis in characteristic two are real, so no conjugation appears. -/
def eprProj : Matrix ((n → F) × (n → F)) ((n → F) × (n → F)) ℂ :=
  Matrix.vecMulVec (epr (F := F) (n := n)) (epr (F := F) (n := n))

theorem eprProj_apply (j i : (n → F) × (n → F)) :
    eprProj (F := F) (n := n) j i
      = if j.1 = j.2 then (if i.1 = i.2 then (Fintype.card (n → F) : ℂ)⁻¹ else 0) else 0 := by
  rw [eprProj, Matrix.vecMulVec_apply, epr, epr]
  by_cases hj : j.1 = j.2
  · rw [if_pos hj, if_pos hj]
    by_cases hi : i.1 = i.2
    · rw [if_pos hi, if_pos hi, ← Complex.ofReal_mul, ← sq, eprScale_sq]
      push_cast
      rfl
    · rw [if_neg hi, if_neg hi, mul_zero]
  · rw [if_neg hj, if_neg hj, zero_mul]

/-- **The Weyl twirl** `E_u tau^W(u) (x) tau^W(u)` on two copies of the ancilla. -/
def twirl (w : (n → F) → Matrix (n → F) (n → F) ℂ) :
    Matrix ((n → F) × (n → F)) ((n → F) × (n → F)) ℂ :=
  (Fintype.card (n → F) : ℂ)⁻¹ • ∑ u : n → F, w u ⊗ₖ w u

/-- One entry of a product of an `X`-type and a `Z`-type Weyl operator: the `Z` factor is diagonal,
so the matrix product is a single term. -/
theorem wX_mul_wZ_apply (u v j i : n → F) :
    (wX u * wZ v) j i = (if j = i + u then (1 : ℂ) else 0) * sgn (trDot v i) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by
      rw [wZ_apply, if_neg hk, mul_zero]) fun hmem => absurd (Finset.mem_univ i) hmem,
    wZ_apply, if_pos rfl, wX_apply]

/-- The product of the two twirls, as one double average of products. -/
theorem twirl_mul_twirl_eq_sum :
    twirl (wX (F := F) (n := n)) * twirl wZ
      = ((Fintype.card (n → F) : ℂ)⁻¹ * (Fintype.card (n → F) : ℂ)⁻¹) •
        ∑ u : n → F, ∑ v : n → F, (wX u * wZ v) ⊗ₖ (wX u * wZ v) := by
  rw [twirl, twirl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => (Matrix.mul_kronecker_mul _ _ _ _).symm

/-- **The product of the two Weyl twirls is the maximally entangled projector.**

This is the one identity behind the swap isometry, and it involves no measurement: averaging
`tau^Z(v) (x) tau^Z(v)` over `v` kills every pair of column indices off the diagonal
(`sum_sgn_trDot`), and averaging `tau^X(u) (x) tau^X(u)` over `u` then leaves exactly the diagonal
pairs of row indices, with weight `1/q^n`.

The paper proves it by an induction over the `n` qudits, having presented the ancilla as an
iterated tensor product. Here the ancilla is a single matrix algebra indexed by `F_q^n`, so the
proof is one entry computation and the induction disappears. -/
theorem twirl_mul_twirl :
    twirl (wX (F := F) (n := n)) * twirl wZ = eprProj := by
  classical
  have hN : (Fintype.card (n → F) : ℂ) ≠ 0 := card_ne_zero
  rw [twirl_mul_twirl_eq_sum]
  ext j i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨i1, i2⟩ := i
  rw [Matrix.smul_apply, eprProj_apply]
  -- the entry of the double sum factors into a row part and a column part
  have hterm : ∀ u v : n → F,
      ((wX u * wZ v) ⊗ₖ (wX u * wZ v)) (j1, j2) (i1, i2)
        = ((if j1 = i1 + u then (1 : ℂ) else 0) * (if j2 = i2 + u then (1 : ℂ) else 0))
          * sgn (trDot v (i1 + i2)) := by
    intro u v
    rw [Matrix.kronecker_apply, wX_mul_wZ_apply, wX_mul_wZ_apply, trDot_add_right, sgn_add]
    ring
  have hentry : (∑ u : n → F, ∑ v : n → F, (wX u * wZ v) ⊗ₖ (wX u * wZ v)) (j1, j2) (i1, i2)
      = (∑ u : n → F, (if j1 = i1 + u then (1 : ℂ) else 0)
            * (if j2 = i2 + u then (1 : ℂ) else 0))
        * ∑ v : n → F, sgn (trDot v (i1 + i2)) := by
    rw [Matrix.sum_apply, Finset.sum_congr rfl fun u (_ : u ∈ univ) => by
        rw [Matrix.sum_apply, Finset.sum_congr rfl fun v (_ : v ∈ univ) => hterm u v,
          ← Finset.mul_sum],
      ← Finset.sum_mul]
  rw [hentry]
  by_cases hi : i1 = i2
  · -- the column indices agree, so the `v`-average is the whole dimension
    rw [if_pos hi, show i1 + i2 = 0 from by rw [hi, add_self_vec], sum_sgn_trDot_zero]
    by_cases hj : j1 = j2
    · -- and the `u`-average picks out the single shift carrying the rows onto the columns
      have hsum : (∑ u : n → F, (if j1 = i1 + u then (1 : ℂ) else 0)
            * (if j2 = i2 + u then (1 : ℂ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (j1 + i1) (fun u _ hu => ?_)
          fun hmem => absurd (Finset.mem_univ (j1 + i1)) hmem]
        · rw [show i1 + (j1 + i1) = j1 from by
              rw [add_comm j1 i1, ← add_assoc, add_self_vec, zero_add], if_pos rfl,
            show i2 + (j1 + i1) = j2 from by
              rw [← hi, add_comm j1 i1, ← add_assoc, add_self_vec, zero_add]; exact hj,
            if_pos rfl, mul_one]
        · by_cases hh : j1 = i1 + u
          · exact absurd (show u = j1 + i1 from by
              rw [hh, add_comm i1 u, add_add_cancel_vec]) hu
          · rw [if_neg hh, zero_mul]
      rw [if_pos hj, hsum, one_mul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hN, mul_one]
    · -- the rows disagree, so no shift can carry both onto the columns
      rw [if_neg hj, Finset.sum_congr rfl fun u (_ : u ∈ univ) => show
          (if j1 = i1 + u then (1 : ℂ) else 0) * (if j2 = i2 + u then (1 : ℂ) else 0) = 0 from by
        by_cases h1 : j1 = i1 + u
        · rw [if_neg fun h2 : j2 = i2 + u => hj (by rw [h1, hi, h2]), mul_zero]
        · rw [if_neg h1, zero_mul], Finset.sum_const_zero, zero_mul, smul_zero]
  · -- the column indices disagree, so the character in the `v`-average is nontrivial
    rw [if_neg hi, sum_sgn_trDot (c := i1 + i2) fun hh => hi ((add_eq_zero_iff_vec i1 i2).mp hh),
      mul_zero, smul_zero, ite_self]

/-! ## From two near-invariances to the overlap

The last step of `lem:qld-swap`, in the state-independent form: two vectors each close to a unit
vector have a large inner product with one another. Both lemmas are elementary, and both are
stated for a bound rather than for the quantity itself, so that no "for small enough" is hidden. -/

section TwoClose

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **A contraction with a large overlap moves a unit vector little.** `||theta - x||^2 =
||theta||^2 - 2 Re<theta, x> + ||x||^2`, and both squared norms are at most one. -/
theorem norm_sub_sq_le_of_re_inner_ge {θ x : E} {δ : ℝ} (hθ : ‖θ‖ = 1) (hx : ‖x‖ ≤ 1)
    (h : 1 - δ / 2 ≤ (inner ℂ θ x : ℂ).re) : ‖θ - x‖ ^ 2 ≤ δ := by
  have hx0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hxs : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  rw [norm_sub_sq (𝕜 := ℂ), hθ]
  simp only [RCLike.re_to_complex]
  nlinarith

/-- **The repaired arithmetic chain of the swap isometry.** If `x` and `y` are each within
`sqrt(delta)` of the same unit vector then `Re<x, y> >= 1 - 2 sqrt(delta) - 2 delta`.

The two ranges are handled separately because the statement carries no smallness assumption. For
`delta <= 1` the bound `||x|| >= 1 - sqrt(delta)` may be squared, and the triangle inequality
`||x - y|| <= 2 sqrt(delta)` gives the claim. For `delta > 1` the same squaring is invalid ---
`1 - sqrt(delta)` is negative --- but there the claim is weaker than the trivial
`Re<x, y> >= -2 delta`, which follows from the triangle inequality and the nonnegativity of the two
squared norms alone. -/
theorem re_inner_ge_of_two_close {θ x y : E} {δ : ℝ} (hδ : 0 ≤ δ) (hθ : ‖θ‖ = 1)
    (hx : ‖θ - x‖ ^ 2 ≤ δ) (hy : ‖θ - y‖ ^ 2 ≤ δ) :
    1 - 2 * Real.sqrt δ - 2 * δ ≤ (inner ℂ x y : ℂ).re := by
  have hs : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ
  have hs0 : (0 : ℝ) ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hxd : ‖θ - x‖ ≤ Real.sqrt δ := by
    rw [show ‖θ - x‖ = Real.sqrt (‖θ - x‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hx
  have hyd : ‖θ - y‖ ≤ Real.sqrt δ := by
    rw [show ‖θ - y‖ = Real.sqrt (‖θ - y‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hy
  -- the triangle inequality on the difference of the two vectors
  have hxy : ‖x - y‖ ≤ 2 * Real.sqrt δ := by
    calc ‖x - y‖ = ‖(θ - y) - (θ - x)‖ := by rw [show (θ - y) - (θ - x) = x - y from by abel]
      _ ≤ ‖θ - y‖ + ‖θ - x‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt δ := by linarith
  have hexp : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y : ℂ).re + ‖y‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
  have hxy2 : ‖x‖ ^ 2 - 2 * (inner ℂ x y : ℂ).re + ‖y‖ ^ 2 ≤ 4 * δ := by
    rw [← hexp]
    nlinarith [norm_nonneg (x - y)]
  rcases le_or_gt δ 1 with hle | hgt
  · -- the squaring is valid, and gives the stated bound
    have hsle : Real.sqrt δ ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
      exact Real.sqrt_le_sqrt hle
    have hxn : 1 - Real.sqrt δ ≤ ‖x‖ := by
      have := norm_sub_norm_le θ x
      rw [hθ] at this
      linarith
    have hyn : 1 - Real.sqrt δ ≤ ‖y‖ := by
      have := norm_sub_norm_le θ y
      rw [hθ] at this
      linarith
    nlinarith
  · -- outside that range the trivial bound is already stronger
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]


/-- **A state with large weight on a projector is close to its normalized projection.** The
appendix's extraction of the auxiliary state: with `x = P theta` for a projector `P`, the
hypothesis `hx` is `<theta, P theta> = ||P theta||^2`, and the conclusion bounds the squared
distance from `theta` to the unit vector along `x`.

This is where the paper's `sqrt` enters, and the reason `lem:qld-swap`'s error is `delta_S^{1/4}`
and not `delta_S^{1/2}`: the overlap is the square root of the weight, and the squared distance is
twice its deficit. -/
theorem norm_sub_normalize_sq_le {θ x : E} {η : ℝ} (hθ : ‖θ‖ = 1)
    (hx : ‖x‖ ^ 2 = (inner ℂ θ x : ℂ).re) (hlt : η < 1)
    (hlow : 1 - η ≤ (inner ℂ θ x : ℂ).re) :
    ‖θ - ((‖x‖⁻¹ : ℝ) : ℂ) • x‖ ^ 2 ≤ 2 - 2 * Real.sqrt (1 - η) := by
  have h0 : (0 : ℝ) < 1 - η := by linarith
  have hxpos : 0 < ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg x) with h | h
    · exfalso
      rw [← h] at hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx
      linarith [hx ▸ hlow]
    · exact h
  -- the norm of the projection is the square root of the weight
  have hnormx : Real.sqrt (1 - η) ≤ ‖x‖ := by
    rw [show ‖x‖ = Real.sqrt (‖x‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm, hx]
    exact Real.sqrt_le_sqrt hlow
  -- the normalized vector is a unit vector whose overlap with `theta` is that norm
  have hunit : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hov : (inner ℂ θ (((‖x‖⁻¹ : ℝ) : ℂ) • x) : ℂ).re = ‖x‖ := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← hx]
    field_simp
  rw [norm_sub_sq (𝕜 := ℂ), hθ, hunit]
  simp only [RCLike.re_to_complex]
  rw [hov]
  linarith

end TwoClose

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.SwapState -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The swap isometry's state estimate (`lem:qld-swap`, item 1)

`MIPRE/Background/QLD/SwapUnitary.lean` proves the two halves of item 1 separately: the algebra
(`swapU_conj_wTilde_X`, `swapU_conj_wTilde_Z`: conjugation by the swap map carries the exact Pauli
observables to bare generalized Paulis, with no error at all), the identity the estimate rests on
(`twirl_mul_twirl`: the product of the two Weyl twirls is the maximally entangled projector), and
the arithmetic that turns two near-invariances into a closeness
(`norm_sub_sq_le_of_re_inner_ge`, `re_inner_ge_of_two_close`, `norm_sub_normalize_sq_le`). What it
does not do is put them together on a state, because `twirl_mul_twirl` lives on the two ancilla
halves alone and the state lives on all four registers.

This file is that assembly. On the space `(C^q)^{(x) n} (x) (C^q)^{(x) n} (x) H` --- the two
ancilla halves adjacent as one register `T x T`, and everything else, the two parties' other
registers and spaces, as one Hilbert space `H` --- the twirls act through `regAct`, their product
is `regAct eprProj` by `twirl_mul_twirl`, and the range of `regAct eprProj` is exactly the vectors
of the form `EPR (x) aux` (`bOp_eprProj_mulVec`). So a state that is nearly invariant under both
twirls is close to a product `EPR (x) aux`, which is item 1.

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The state of item 1 is a vector
`θ` of the `ℓ²` sum `Ampl (T x T) H` of an arbitrary complex Hilbert space `H` --- in use, a vector
of the register model `N.reg T` of a bipartite model, whose space is `Ampl (T x T) N.H` --- and a
matrix `P` of scalars on the two halves acts on it as `regAct P`
(`MIPRE/Foundations/EPRContraction.lean`), which in a register model is the product of the two
players' register operators (`BipartiteModel.expand_π_smulKron_one_mul`). The product state is
`auxVec aux = EPR (x) aux`, with `aux` a vector of `H`, and at `aux = N.ψ` it is the register
model's own state (`reg_ψ_eq_auxVec`). The contraction `∑_s EPR_s θ_s` is a finite sum of vectors of
`H`, so nothing needs `H` to be finite-dimensional; the matrix statement on `R x (T x T) → ℂ` is the
case `H = ℂ^R`, up to the order of the factors. The finite-register lemmas --- the twirl as a
self-adjoint idempotent, the entangled projector, `syn_mul_syn` --- are unchanged.

The self-consistency that supplies the two near-invariances --- `W~^e(u-tilde)` on one party agrees
with `W~^e(u-tilde)` on the other, on average over a *uniform* `u-tilde` --- is the paper's second
item of `lem:qld-construct-the-paulis` and is a hypothesis here, not a conclusion. It is the piece
of stage 5 that remains.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The twirl is a self-adjoint contraction -/

section Twirl

variable {N : Type*} [Fintype N]

/-- The state norm of a sum is at most the sum of the state norms. -/
theorem snorm_sum_le {ι : Type*} (v : N → ℂ) (s : Finset ι) (f : ι → Matrix N N ℂ) :
    snorm v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, snorm v (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, snorm, Matrix.zero_mulVec, evec_zero,
        norm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (snorm_add_le v _ _) (by linarith)

end Twirl

section TwirlWeyl

/-- Each term of the twirl is a unitary, being the square of a self-adjoint involution. -/
theorem kron_self_isometry {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w)
    (u : n → F) : (w u ⊗ₖ w u)ᴴ * (w u ⊗ₖ w u) = 1 := by
  rw [Matrix.conjTranspose_kronecker, hw.selfAdjoint, ← Matrix.mul_kronecker_mul,
    show w u * w u = 1 from by rw [← hw.map_add, add_self_vec, hw.map_zero],
    Matrix.one_kronecker_one]

omit [Algebra (ZMod 2) F] in
/-- **The twirl is self-adjoint.** -/
theorem twirl_conjTranspose {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w) :
    (twirl w)ᴴ = twirl w := by
  have hsa : (∑ u : n → F, w u ⊗ₖ w u)ᴴ = ∑ u : n → F, w u ⊗ₖ w u := by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Matrix.conjTranspose_kronecker, hw.selfAdjoint]
  have hc : star ((Fintype.card (n → F) : ℂ))⁻¹ = ((Fintype.card (n → F) : ℂ))⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_natCast]
  ext i j
  simp only [twirl, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [star_mul', hc, ← Matrix.conjTranspose_apply, hsa]

/-- **The twirl is a contraction**: an average of `q^n` unitaries. -/
theorem snorm_twirl_le {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w)
    (v : (n → F) × (n → F) → ℂ) : snorm v (twirl w) ≤ ‖evec v‖ := by
  have hcard : (0 : ℝ) < (Fintype.card (n → F) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hterm : ∀ u : n → F, snorm v (w u ⊗ₖ w u) = ‖evec v‖ := fun u =>
    norm_evec_mulVec_of_isometry (kron_self_isometry hw u) v
  rw [twirl, snorm_smul]
  have hsum : snorm v (∑ u : n → F, w u ⊗ₖ w u) ≤ (Fintype.card (n → F) : ℝ) * ‖evec v‖ := by
    refine le_trans (snorm_sum_le v univ _) ?_
    rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => hterm u, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hnorm : ‖((Fintype.card (n → F) : ℂ))⁻¹‖ = ((Fintype.card (n → F) : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnorm]
  calc ((Fintype.card (n → F) : ℝ))⁻¹ * snorm v (∑ u : n → F, w u ⊗ₖ w u)
      ≤ ((Fintype.card (n → F) : ℝ))⁻¹ * ((Fintype.card (n → F) : ℝ) * ‖evec v‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ‖evec v‖ := by field_simp

/-- **The twirl is a projection.** The Weyl family is a homomorphism, so the double average
collapses: for each `s` there are exactly `q^n` pairs `(u, v)` with `u + v = s`. -/
theorem twirl_mul_self {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w) :
    twirl w * twirl w = twirl w := by
  have hinner : ∀ u : n → F,
      (∑ v : n → F, (w u ⊗ₖ w u) * (w v ⊗ₖ w v)) = ∑ s : n → F, w s ⊗ₖ w s := by
    intro u
    rw [Finset.sum_congr rfl fun v (_ : v ∈ univ) => by
      rw [← Matrix.mul_kronecker_mul, ← hw.map_add]]
    exact Equiv.sum_comp (Equiv.addLeft u) fun s => w s ⊗ₖ w s
  have hcard : (Fintype.card (n → F) : ℂ) ≠ 0 := card_ne_zero
  rw [twirl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul,
    Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [Finset.mul_sum, hinner u],
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  field_simp

end TwirlWeyl

/-! ## The maximally entangled projector -/

section EprProj

omit [Field F] [Algebra (ZMod 2) F] in
/-- The maximally entangled vector is real, so it is its own conjugate. -/
theorem conj_epr (p : (n → F) × (n → F)) :
    (starRingEnd ℂ) (epr (F := F) (n := n) p) = epr p := by
  rw [epr]
  by_cases h : p.1 = p.2
  · rw [if_pos h, Complex.conj_ofReal]
  · rw [if_neg h, map_zero]

omit [Field F] [Algebra (ZMod 2) F] in
theorem star_epr : star (epr (F := F) (n := n)) = epr :=
  funext fun p => conj_epr p

omit [Field F] [Algebra (ZMod 2) F] in
theorem eprProj_conjTranspose : (eprProj (F := F) (n := n))ᴴ = eprProj := by
  ext i j
  simp only [Matrix.conjTranspose_apply, eprProj, Matrix.vecMulVec_apply, RCLike.star_def]
  rw [map_mul, conj_epr, conj_epr, mul_comm]

theorem epr_dotProduct : epr (F := F) (n := n) ⬝ᵥ epr = 1 := by
  rw [← epr_unit (F := F) (n := n), star_epr]

/-- The maximally entangled projector is idempotent, because the state is a unit vector. -/
theorem eprProj_mul_self : eprProj (F := F) (n := n) * eprProj = eprProj := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [eprProj, Matrix.vecMulVec_apply]
  rw [Finset.sum_congr rfl fun k (_ : k ∈ univ) =>
      show epr (F := F) (n := n) i * epr k * (epr k * epr j)
        = (epr i * epr j) * (epr k * epr k) from by ring,
    ← Finset.mul_sum]
  rw [show (∑ k : (n → F) × (n → F), epr (F := F) (n := n) k * epr k) = 1 from epr_dotProduct,
    mul_one]

end EprProj

/-! ## Item 1 of `lem:qld-swap` -/

section Item1

open scoped InnerProductSpace
open OperatorMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The state the swap isometry lands on: the maximally entangled pair on the two ancilla halves,
tensored with an auxiliary vector of everything else. -/
def auxVec (aux : H) : Ampl ((n → F) × (n → F)) H :=
  WithLp.toLp 2 fun t => epr (F := F) (n := n) t • aux

omit [CompleteSpace H] in
/-- The product state has the norm of its auxiliary vector, the entangled pair being a unit
vector. -/
theorem norm_auxVec (aux : H) : ‖auxVec (F := F) (n := n) aux‖ = ‖aux‖ := by
  rw [auxVec, norm_toLp_smul, ← Introspection.registerEPR_eq_weyl,
    Introspection.registerEPR_norm, one_mul]

omit [Field F] [Algebra (ZMod 2) F] [CompleteSpace H] in
theorem auxVec_smul (c : ℂ) (aux : H) :
    auxVec (F := F) (n := n) (c • aux) = c • auxVec (F := F) (n := n) aux := by
  ext t
  rw [auxVec, auxVec, PiLp.toLp_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_comm]

omit [Field F] [Algebra (ZMod 2) F] in
/-- **The product state of a register model is its own state**: `N.reg T` is `N` with the
entangled pair adjoined. -/
theorem reg_ψ_eq_auxVec {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
    [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
    (N : BipartiteModel 𝒞 𝒜 ℬ) : (N.reg (n → F)).ψ = auxVec (F := F) (n := n) N.ψ :=
  rfl

omit [Field F] [Algebra (ZMod 2) F] in
/-- The twirl acts on the register as the average of the products of the two halves' Weyl
operators. -/
theorem regAct_twirl (w : (n → F) → Matrix (n → F) (n → F) ℂ) :
    regAct (H := H) (twirl w)
      = (Fintype.card (n → F) : ℂ)⁻¹ • ∑ u : n → F, regAct (w u ⊗ₖ w u) := by
  rw [twirl, regAct_smul, regAct_sum]

omit [Field F] [Algebra (ZMod 2) F] in
/-- **Applying `|EPR><EPR| (x) 1` produces a product vector**, which is where item 1's auxiliary
state comes from: the first factor is the maximally entangled state and the second is the partial
overlap with it. -/
theorem bOp_eprProj_mulVec (θ : Ampl ((n → F) × (n → F)) H) :
    regAct (eprProj (F := F) (n := n)) θ
      = auxVec (F := F) (n := n) (∑ s, epr (F := F) (n := n) s • θ s) := by
  rw [eprProj, regAct_vecMulVec]
  rfl

/-- **The state estimate of `lem:qld-swap`, item 1.**

A unit state that is nearly invariant under both Weyl twirls on its two ancilla halves is close to
a product `EPR (x) aux`. The two hypotheses are what the self-consistency of the exact Pauli
observables supplies after conjugation by the swap map (`swapU_conj_wTilde_X`,
`swapU_conj_wTilde_Z` carry `W~^e(u-tilde)` to `1 (x) tau^W(e u-tilde)` with no error), and they
are hypotheses here rather than conclusions: that self-consistency, at a *uniform* `u-tilde`, is
the paper's second item of `lem:qld-construct-the-paulis`.

The estimate itself is the appendix's, in the repaired form: `2 - 2 sqrt(1 - eta)` with
`eta = 2 sqrt(delta) + 2 delta`, which is `O(sqrt(delta))`. The state is any unit vector of
`Ampl (T x T) H`, and `aux` is a unit vector of `H`: the normalized contraction of `θ` against the
entangled pair. -/
theorem exists_auxVec_close (θ : Ampl ((n → F) × (n → F)) H) (hθ : ‖θ‖ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hlt : 2 * Real.sqrt δ + 2 * δ < 1)
    (hX : 1 - δ / 2 ≤ (⟪θ, regAct (twirl (wX (F := F) (n := n))) θ⟫_ℂ).re)
    (hZ : 1 - δ / 2 ≤ (⟪θ, regAct (twirl (wZ (F := F) (n := n))) θ⟫_ℂ).re) :
    ∃ aux : H, ‖aux‖ = 1 ∧
      ‖θ - auxVec (F := F) (n := n) aux‖ ^ 2
        ≤ 2 - 2 * Real.sqrt (1 - (2 * Real.sqrt δ + 2 * δ)) := by
  -- the lifted twirls and the lifted entangled projector are orthogonal projections
  have hPX : IsStarProjection (regAct (H := H) (twirl (wX (F := F) (n := n)))) :=
    isStarProjection_regAct (twirl_conjTranspose isWeylFamily_wX)
      (twirl_mul_self isWeylFamily_wX)
  have hPZ : IsStarProjection (regAct (H := H) (twirl (wZ (F := F) (n := n)))) :=
    isStarProjection_regAct (twirl_conjTranspose isWeylFamily_wZ)
      (twirl_mul_self isWeylFamily_wZ)
  have hPE : IsStarProjection (regAct (H := H) (eprProj (F := F) (n := n))) :=
    isStarProjection_regAct eprProj_conjTranspose eprProj_mul_self
  -- an orthogonal projection is a contraction, and its weight is the squared norm of the image
  have hle : ∀ {P : Ampl ((n → F) × (n → F)) H →L[ℂ] Ampl ((n → F) × (n → F)) H},
      IsStarProjection P → ‖P θ‖ ≤ 1 := fun hP => by
    have h := Op.bnd_one_of_isStarProjection hP θ
    rwa [hθ, mul_one] at h
  have hsq : ∀ {P : Ampl ((n → F) × (n → F)) H →L[ℂ] Ampl ((n → F) × (n → F)) H},
      IsStarProjection P → ‖P θ‖ ^ 2 = (⟪θ, P θ⟫_ℂ).re := fun {P} hP => by
    have h := Op.snorm_sq_eq_qform θ P
    rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at h
    exact h
  have hXd := norm_sub_sq_le_of_re_inner_ge hθ (hle hPX) hX
  have hZd := norm_sub_sq_le_of_re_inner_ge hθ (hle hPZ) hZ
  have hin := re_inner_ge_of_two_close hδ hθ hXd hZd
  -- the overlap of the two twirled states is the weight on the entangled projector
  have hQ : ⟪regAct (H := H) (twirl (wX (F := F) (n := n))) θ,
        regAct (H := H) (twirl (wZ (F := F) (n := n))) θ⟫_ℂ
      = ⟪θ, regAct (H := H) (eprProj (F := F) (n := n)) θ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hPX.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, ← regAct_mul, twirl_mul_twirl]
  obtain ⟨x, hxdef⟩ : ∃ x, x = regAct (H := H) (eprProj (F := F) (n := n)) θ := ⟨_, rfl⟩
  have hxsq : ‖x‖ ^ 2 = (⟪θ, x⟫_ℂ).re := by
    rw [hxdef]
    exact hsq hPE
  have hlow : 1 - (2 * Real.sqrt δ + 2 * δ) ≤ (⟪θ, x⟫_ℂ).re := by
    rw [hxdef, ← hQ]
    linarith
  have hmain := norm_sub_normalize_sq_le hθ hxsq hlt hlow
  have hxpos : 0 < ‖x‖ := by
    have h2 : 0 < ‖x‖ ^ 2 := by rw [hxsq]; linarith
    nlinarith [norm_nonneg x]
  -- the projection is a product with the entangled pair, so its normalization is an `auxVec`
  have hx : x = auxVec (F := F) (n := n) (∑ s, epr (F := F) (n := n) s • θ s) := by
    rw [hxdef, bOp_eprProj_mulVec]
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • ∑ s, epr (F := F) (n := n) s • θ s, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      ← norm_auxVec (F := F) (n := n) (∑ s, epr (F := F) (n := n) s • θ s), ← hx,
      inv_mul_cancel₀ hxpos.ne']
  · rw [auxVec_smul, ← hx]
    exact hmain

end Item1

/-! ## The combinatorial core of the self-consistency chain

`lem:qld-pauli-selfcons` --- the paper's second item of `lem:qld-construct-the-paulis`, and the
hypothesis of `exists_auxVec_close` above --- turns on one algebraic identity, the justification of
its display `eq:qld-pulling-2b`: the syndrome projector at the probe `u-tilde` and the syndrome
projector at the probe `ind_m(u)` multiply to the projector onto the outcomes satisfying both
conditions. That identity is here; the approximation steps around it are not. -/

section Joint

/-- **Two syndrome projectors of the same Weyl family, at different probes, multiply to the joint
one.** Off the diagonal the spectral projectors annihilate each other, so only the eigenvalue
patterns lying in both level sets survive. -/
theorem syn_mul_syn {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w)
    (v v' : n → F) (a a' : F) :
    syn w v a * syn w v' a'
      = ∑ e ∈ univ.filter fun e => dotF e v = a ∧ dotF e v' = a', proj w e := by
  classical
  rw [syn, syn, Finset.sum_mul]
  have hterm : ∀ e ∈ univ.filter fun e : n → F => dotF e v = a,
      (proj w e * ∑ e' ∈ univ.filter fun e' : n → F => dotF e' v' = a', proj w e')
        = if dotF e v' = a' then proj w e else 0 := by
    intro e _
    rw [Finset.mul_sum]
    by_cases hs : dotF e v' = a'
    · rw [if_pos hs,
        Finset.sum_eq_single e
          (fun e' _ he' => by rw [proj_mul_proj hw, if_neg fun hh => he' hh.symm])
          fun hmem => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩) hmem,
        proj_mul_proj hw, if_pos rfl]
    · rw [if_neg hs]
      refine Finset.sum_eq_zero fun e' he' => ?_
      refine (proj_mul_proj hw e e').trans (if_neg fun hh : e = e' => hs ?_)
      rw [hh]
      exact (Finset.mem_filter.mp he').2
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]

end Joint

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.CLPresentation -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The actual three-level Pauli question presentations

The ambient coordinates are precisely the two points, the seed, the raw
direction, and the two scalars in `Content`. The presentation reads the seed,
then the selected direction, then the point and scalar registers. Its full
evaluation is the question map of the existing twenty-six-type Pauli game.
These are concrete field-valued presentations; uniform binary execution is
a separate layer.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Finset Classical
set_option linter.unusedSectionVars false

/-- The `3m+3` field coordinates in the actual Pauli sample. -/
inductive Coord (m : ℕ)
  | point (W : Bas) (i : Fin m)
  | seed
  | direction (i : Fin m)
  | scalar (W : Bas)
  deriving DecidableEq, Fintype

def coordEquiv (m : ℕ) : Coord m ≃ ((Bas × Fin m) ⊕ (Unit ⊕ (Fin m ⊕ Bas))) where
  toFun
    | .point W i => .inl (W, i)
    | .seed => .inr (.inl ())
    | .direction i => .inr (.inr (.inl i))
    | .scalar W => .inr (.inr (.inr W))
  invFun
    | .inl (W, i) => .point W i
    | .inr (.inl _) => .seed
    | .inr (.inr (.inl i)) => .direction i
    | .inr (.inr (.inr W)) => .scalar W
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with ⟨W, i⟩ | (u | (i | W)) <;> rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

def contentVector (c : Content F m) : Coord m → F
  | .point .X i => c.uX i
  | .point .Z i => c.uZ i
  | .seed => c.s
  | .direction i => c.v i
  | .scalar .X => c.rX
  | .scalar .Z => c.rZ

def vectorContent (x : Coord m → F) : Content F m :=
  ⟨fun i => x (.point .X i), fun i => x (.point .Z i), x .seed,
    fun i => x (.direction i), x (.scalar .X), x (.scalar .Z)⟩

def contentEquiv : Content F m ≃ (Coord m → F) where
  toFun := contentVector
  invFun := vectorContent
  left_inv c := by cases c; rfl
  right_inv x := by
    funext i
    cases i with
    | point W i => cases W <;> rfl
    | scalar W => cases W <;> rfl
    | seed => rfl
    | direction i => rfl

def seedSet (m : ℕ) : Finset (Coord m) := {.seed}

def directionSet (m : ℕ) : Finset (Coord m) :=
  univ.filter fun c => match c with | .direction _ => True | _ => False

def finalSet (m : ℕ) : Finset (Coord m) := (seedSet m ∪ directionSet m)ᶜ

theorem direction_subset (m : ℕ) : directionSet m ⊆ univ \ seedSet m := by
  intro c hc
  cases c <;> simp_all [seedSet, directionSet]

theorem remainder_eq (m : ℕ) :
    (univ \ seedSet m) \ directionSet m = finalSet m := by
  ext c
  simp [finalSet]

/-- A point-register linear map, zero on all other content coordinates. -/
def pointMap (W : Bas) (L : (Fin m → F) →ₗ[F] (Fin m → F)) :
    CL.RegLinear F (finalSet m) where
  toLinearMap :=
    { toFun := fun x c => match c with
        | .point W' i => if W' = W then L (fun j => x (.point W j)) i else 0
        | _ => 0
      map_add' x y := by
        funext c
        cases c with
        | point W' i =>
          by_cases h : W' = W
          · simp only [if_pos h, Pi.add_apply]
            exact congrFun (L.map_add (fun j => x (.point W j))
              (fun j => y (.point W j))) i
          · simp only [if_neg h, Pi.add_apply, add_zero]
        | seed => simp
        | direction i => simp
        | scalar W => simp
      map_smul' a x := by
        funext c
        cases c with
        | point W' i =>
          by_cases h : W' = W
          · simp only [if_pos h, Pi.smul_apply]
            exact congrFun (L.map_smul a (fun j => x (.point W j))) i
          · simp only [if_neg h, Pi.smul_apply, smul_zero]
        | seed => simp
        | direction i => simp
        | scalar W => simp }
  proj_comp_proj' x := by
    funext c
    cases c with
    | point W' i =>
      simp [CL.proj_apply, finalSet, seedSet, directionSet]
    | seed => simp [CL.proj_apply, finalSet, seedSet, directionSet]
    | direction i => simp [CL.proj_apply, finalSet, seedSet, directionSet]
    | scalar W => simp [CL.proj_apply, finalSet, seedSet, directionSet]

def directionMap (i : Fin m) : CL.RegLinear F (directionSet m) where
  toLinearMap :=
    { toFun := fun x c => match c with
        | .direction j => if j < i then 0 else x (.direction j)
        | _ => 0
      map_add' x y := by
        funext c
        cases c with
        | direction j => by_cases h : j < i <;> simp [h]
        | point W j => simp
        | seed => simp
        | scalar W => simp
      map_smul' a x := by
        funext c
        cases c with
        | direction j => by_cases h : j < i <;> simp [h]
        | point W j => simp
        | seed => simp
        | scalar W => simp }
  proj_comp_proj' x := by
    funext c
    cases c <;> simp [CL.proj_apply, directionSet]

def seedMap : Ty → CL.RegLinear F (seedSet m)
  | .aline _ | .dline _ => CL.RegLinear.id _
  | _ => 0

@[simp] theorem pointMap_apply (W : Bas)
    (L : (Fin m → F) →ₗ[F] (Fin m → F)) (x : Coord m → F) (c : Coord m) :
    pointMap W L x c = (match c with
      | .point W' i => if W' = W then L (fun j => x (.point W j)) i else 0
      | _ => 0) := rfl

@[simp] theorem directionMap_apply (i : Fin m) (x : Coord m → F) (c : Coord m) :
    directionMap i x c = (match c with
      | .direction j => if j < i then 0 else x (.direction j)
      | _ => 0) := rfl

variable [NeZero m]

def secondMap (hm : m ∣ Fintype.card F) (t : Ty) (s : F) :
    CL.RegLinear F (directionSet m) :=
  match t with
  | .dline _ => directionMap (LIDT.CL.chi hm s)
  | _ => 0

def finalMap (hm : m ∣ Fintype.card F) (t : Ty) (s : F) (v : Fin m → F) :
    CL.RegLinear F (finalSet m) :=
  match t with
  | .point W => pointMap W LinearMap.id
  | .aline W => pointMap W
      (CL.canonLin (Submodule.span F {Pi.single (LIDT.CL.chi hm s) 1}))
  | .dline W => pointMap W (CL.canonLin (Submodule.span F {v}))
  | .pauli _ => 0
  | _ => CL.RegLinear.id _

/-- All twenty-six full question maps, with an explicit three-stage register
partition. Trivial stages are retained for the lower-level question types. -/
def presentation (hm : m ∣ Fintype.card F) (t : Ty) : CL.CLFun F (Coord m) 3 :=
  .cons (seedSet m) (seedMap t) fun y =>
    .cons (directionSet m) (secondMap hm t (y .seed)) fun z =>
      .cons (finalSet m) (finalMap hm t (y .seed) (fun i => z (.direction i)))
        fun _ => .zero

theorem presentation_exactlyOn (hm : m ∣ Fintype.card F) (t : Ty) :
    (presentation hm t).ExactlyOn univ := by
  refine ⟨subset_univ _, fun _ => ⟨direction_subset m, fun _ => ?_⟩⟩
  rw [remainder_eq]
  exact ⟨Subset.rfl, fun _ => by simp⟩

/-- Decode the actual content carried by a question of the specified type. -/
def questionOfVector (t : Ty) (x : Coord m → F) : Question F m :=
  let c := vectorContent x
  match t with
  | .point W => .point W (c.pt W)
  | .aline W => .aline W (c.pt W) c.s
  | .dline W => .dline W (c.pt W) c.s c.v
  | .pauli W => .pauli W
  | .pairB W => .pairB W c.omega
  | .pair => .pair c.omega
  | .con i => .con i c.omega
  | .var j => .var j c.omega

/-- Full evaluation produces exactly the seeded question in `QLD.Game`,
including its seed-dependent diagonal direction and canonical base point. -/
theorem questionOfVector_presentation (hm : m ∣ Fintype.card F)
    (t : Ty) (c : Content F m) :
    questionOfVector t ((presentation hm t).eval (contentVector c)) = c.question hm t := by
  cases t <;> (try cases ‹Bas›) <;>
    simp only [questionOfVector, presentation, seedMap, secondMap, finalMap,
      CL.CLFun.eval, CL.RegLinear.zero_apply, CL.RegLinear.id_apply,
      pointMap_apply, directionMap_apply, Pi.add_apply, Pi.zero_apply,
      vectorContent, Content.question, Content.pt, Content.omega,
      LIDT.CL.rep]
  all_goals
    simp [CL.proj_apply, seedSet, directionSet, finalSet, contentVector]
  all_goals constructor <;> rfl

/-- Full Pauli questions have the literal zero content needed by the
introspection sampling and first-hiding edges. -/
theorem presentation_pauli_eval (hm : m ∣ Fintype.card F)
    (W : Bas) (x : Coord m → F) : (presentation hm (.pauli W)).eval x = 0 := by
  simp [presentation, seedMap, secondMap, finalMap]

/-- Numbering the existing random content preserves its uniform law. -/
def sampleEquiv : Sample F m ≃ (TyEdge × (Coord m → F)) :=
  Equiv.prodCongr (Equiv.refl _) contentEquiv

/-- The actual Pauli game's question law is generated by the constructed CL
family, using a uniformly chosen graph edge and a common ambient vector. -/
theorem qldGame_mu_presentation [Algebra (ZMod 2) F] {d : ℕ}
    (hm : m ∣ Fintype.card F) (x y : Question F m) :
    (qldGame (d := d) hm).μ x y =
      SampledGame.dist
        (fun p : TyEdge × (Coord m → F) =>
          questionOfVector p.1.val.1 ((presentation hm p.1.val.1).eval p.2))
        (fun p : TyEdge × (Coord m → F) =>
          questionOfVector p.1.val.2 ((presentation hm p.1.val.2).eval p.2)) x y := by
  change (∑ p : Sample F m, (Fintype.card (Sample F m) : ℝ)⁻¹ *
    if (p.2.question hm p.1.val.1, p.2.question hm p.1.val.2) = (x, y)
      then 1 else 0) = _
  unfold SampledGame.dist
  rw [← Finset.mul_sum, Fintype.card_congr (sampleEquiv (F := F) (m := m))]
  congr 1
  refine Fintype.sum_equiv sampleEquiv _ _ fun p => ?_
  simp only [sampleEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    contentEquiv, Equiv.coe_fn_mk, questionOfVector_presentation]

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.CLBinary -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Binary coordinates for the concrete Pauli CL family

A supplied basis of the actual finite field converts the twenty-six concrete
presentations into three-level binary presentations on `(3m+3)t` numbered
coordinates. The theorems identify both the exact question map and the
existing Pauli game's joint question law. No executable or uniform runtime
claim is part of this coordinate conversion.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Finset Classical
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] {m t : ℕ} [NeZero m]

def basisFin : Bas ≃ Fin 2 where
  toFun | .X => 0 | .Z => 1
  invFun i := if i = 0 then .X else .Z
  left_inv W := by cases W <;> rfl
  right_inv i := by fin_cases i <;> rfl

def unitIndex : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := by fin_cases i; rfl

/-- Field coordinates in the fixed order: `uX`, `uZ`, seed, direction,
`rX`, `rZ`. The numbering contains no arbitrary finite-type enumeration. -/
def coordNumbering (m : ℕ) : Coord m ≃ Fin (3 * m + 3) :=
  let points : Bas × Fin m ≃ Fin (2 * m) :=
    (Equiv.prodCongr basisFin (Equiv.refl _)).trans finProdFinEquiv
  let tail : Unit ⊕ (Fin m ⊕ Bas) ≃ Fin (1 + (m + 2)) :=
    (Equiv.sumCongr unitIndex
      ((Equiv.sumCongr (Equiv.refl _) basisFin).trans finSumFinEquiv)).trans finSumFinEquiv
  ((coordEquiv m).trans ((Equiv.sumCongr points tail).trans finSumFinEquiv)).trans
    (finCongr (by omega))

@[simp] theorem coordNumbering_point_X (m : ℕ) (i : Fin m) :
    (coordNumbering m (.point .X i)).val = i.val := by
  simp [coordNumbering, coordEquiv, basisFin, finProdFinEquiv, finSumFinEquiv]

@[simp] theorem coordNumbering_point_Z (m : ℕ) (i : Fin m) :
    (coordNumbering m (.point .Z i)).val = m + i.val := by
  simp [coordNumbering, coordEquiv, basisFin, finProdFinEquiv, finSumFinEquiv]
  omega

@[simp] theorem coordNumbering_seed (m : ℕ) :
    (coordNumbering m .seed).val = 2 * m := by
  simp [coordNumbering, coordEquiv, unitIndex, finSumFinEquiv]

@[simp] theorem coordNumbering_direction (m : ℕ) (i : Fin m) :
    (coordNumbering m (.direction i)).val = 2 * m + 1 + i.val := by
  simp [coordNumbering, coordEquiv, finSumFinEquiv]
  omega

@[simp] theorem coordNumbering_scalar_X (m : ℕ) :
    (coordNumbering m (.scalar .X)).val = 3 * m + 1 := by
  simp [coordNumbering, coordEquiv, basisFin, finSumFinEquiv]
  omega

@[simp] theorem coordNumbering_scalar_Z (m : ℕ) :
    (coordNumbering m (.scalar .Z)).val = 3 * m + 2 := by
  simp [coordNumbering, coordEquiv, basisFin, finSumFinEquiv]
  omega

/-- Each field coordinate is followed by its `t` bits in basis order. -/
def binaryCoordEquiv (m t : ℕ) : Coord m × Fin t ≃ Fin ((3 * m + 3) * t) :=
  (Equiv.prodCongr (coordNumbering m) (Equiv.refl _)).trans finProdFinEquiv

theorem binaryCoordEquiv_val (m t : ℕ) (c : Coord m) (j : Fin t) :
    (binaryCoordEquiv m t (c, j)).val = (coordNumbering m c).val * t + j.val := by
  simp [binaryCoordEquiv, finProdFinEquiv, mul_comm, add_comm]

def binaryVectorEquiv (b : Module.Basis (Fin t) (ZMod 2) F) :
    (Coord m → F) ≃ₗ[ZMod 2] (Fin ((3 * m + 3) * t) → ZMod 2) :=
  (CL.downsizeEquiv b).trans (CL.reindexEquiv (binaryCoordEquiv m t))

theorem binaryVectorEquiv_apply (b : Module.Basis (Fin t) (ZMod 2) F)
    (x : Coord m → F) (c : Coord m) (j : Fin t) :
    binaryVectorEquiv b x (binaryCoordEquiv m t (c, j)) = b.repr (x c) j := by
  simp only [binaryVectorEquiv, LinearEquiv.trans_apply, CL.reindexEquiv_apply,
    Equiv.symm_apply_apply, CL.downsizeEquiv_apply]

def binaryPresentation (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) :
    CL.CLFun (ZMod 2) (Fin ((3 * m + 3) * t)) 3 :=
  ((presentation hm T).downsize b).reindex (binaryCoordEquiv m t)

theorem binaryPresentation_exactlyOn (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) :
    (binaryPresentation hm b T).ExactlyOn univ := by
  have h := ((presentation_exactlyOn hm T).downsize b).reindex (binaryCoordEquiv m t)
  simpa only [binaryPresentation, Finset.univ_product_univ, Finset.map_univ_equiv] using h

/-- Evaluation agrees with the actual field presentation under the binary
coordinate equivalence. -/
theorem binaryPresentation_eval (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (x : Coord m → F) :
    (binaryPresentation hm b T).eval (binaryVectorEquiv b x) =
      binaryVectorEquiv b ((presentation hm T).eval x) := by
  change (((presentation hm T).downsize b).reindex (binaryCoordEquiv m t)).eval
    (CL.reindexEquiv (binaryCoordEquiv m t) (CL.downsizeEquiv b x)) = _
  rw [CL.CLFun.eval_reindex, CL.CLFun.eval_downsize]
  rfl

theorem binaryPresentation_pauli_eval (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (W : Bas)
    (x : Fin ((3 * m + 3) * t) → ZMod 2) :
    (binaryPresentation hm b (.pauli W)).eval x = 0 := by
  obtain ⟨z, rfl⟩ := (binaryVectorEquiv (m := m) b).surjective x
  rw [binaryPresentation_eval, presentation_pauli_eval, map_zero]

/-- Decode the binary content of a question of the given type. -/
def binaryQuestion (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty)
    (x : Fin ((3 * m + 3) * t) → ZMod 2) : Question F m :=
  questionOfVector T ((binaryVectorEquiv b).symm x)

theorem binaryQuestion_presentation (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (c : Content F m) :
    binaryQuestion b T ((binaryPresentation hm b T).eval
      (binaryVectorEquiv b (contentVector c))) = c.question hm T := by
  rw [binaryPresentation_eval]
  unfold binaryQuestion
  rw [LinearEquiv.symm_apply_apply, questionOfVector_presentation]

def binarySampleEquiv (b : Module.Basis (Fin t) (ZMod 2) F) :
    Sample F m ≃ (TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2)) :=
  Equiv.prodCongr (Equiv.refl _) (contentEquiv.trans (binaryVectorEquiv b).toEquiv)

/-- The existing Pauli game is exactly the decoded binary CL sampler law,
including its uniform ordered-edge choice. -/
theorem qldGame_mu_binaryPresentation {d : ℕ} (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (x y : Question F m) :
    (qldGame (d := d) hm).μ x y =
      SampledGame.dist
        (fun p : TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2) =>
          binaryQuestion b p.1.val.1 ((binaryPresentation hm b p.1.val.1).eval p.2))
        (fun p : TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2) =>
          binaryQuestion b p.1.val.2 ((binaryPresentation hm b p.1.val.2).eval p.2))
        x y := by
  change (∑ p : Sample F m, (Fintype.card (Sample F m) : ℝ)⁻¹ *
    if (p.2.question hm p.1.val.1, p.2.question hm p.1.val.2) = (x, y)
      then 1 else 0) = _
  unfold SampledGame.dist
  rw [← Finset.mul_sum, Fintype.card_congr (binarySampleEquiv (m := m) b)]
  congr 1
  refine Fintype.sum_equiv (binarySampleEquiv b) _ _ fun p => ?_
  simp only [binarySampleEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.trans_apply, contentEquiv, Equiv.coe_fn_mk,
    LinearEquiv.coe_toEquiv, binaryQuestion_presentation]

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.CLExplicitSeed -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Pauli sampling with the explicit binary seed enumeration

The sampler retains its canonical binary seed and uses the efficient high-bit
selector. Only the mathematical decoder permutes that seed to the enumeration
used in `qldGame`. A permutation of the common random content proves equality
with the existing QLD question law, including the line seeds in the questions.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL.ExplicitSeed
open Finset Classical
open MIPRE.Introspection.SeedProgram
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

def secondMap (χ : F → Fin m) (t : Ty) (s : F) :
    CL.RegLinear F (directionSet m) :=
  match t with
  | .dline _ => directionMap (χ s)
  | _ => 0

def finalMap (χ : F → Fin m) (t : Ty) (s : F) (v : Fin m → F) :
    CL.RegLinear F (finalSet m) :=
  match t with
  | .point W => pointMap W LinearMap.id
  | .aline W => pointMap W (CL.canonLin (Submodule.span F {Pi.single (χ s) 1}))
  | .dline W => pointMap W (CL.canonLin (Submodule.span F {v}))
  | .pauli _ => 0
  | _ => CL.RegLinear.id _

/-- The concrete three-stage presentation with a specified seed selector. -/
def presentation (χ : F → Fin m) (t : Ty) : CL.CLFun F (Coord m) 3 :=
  .cons (seedSet m) (seedMap t) fun y =>
    .cons (directionSet m) (secondMap χ t (y .seed)) fun z =>
      .cons (finalSet m) (finalMap χ t (y .seed) (fun i => z (.direction i)))
        fun _ => .zero

theorem presentation_exactlyOn (χ : F → Fin m) (t : Ty) :
    (presentation χ t).ExactlyOn univ := by
  refine ⟨subset_univ _, fun _ => ⟨?_, fun _ => ?_⟩⟩
  · intro c hc
    cases c <;> simp_all [seedSet, directionSet]
  · have he : (univ \ seedSet m) \ directionSet m = finalSet m := by
      ext c
      simp [finalSet]
    rw [he]
    exact ⟨Subset.rfl, fun _ => by simp⟩

/-- Permute just the shared seed; all other random content stays fixed. -/
def contentPermutation (π : F ≃ F) : Content F m ≃ Content F m where
  toFun c := ⟨c.uX, c.uZ, π c.s, c.v, c.rX, c.rZ⟩
  invFun c := ⟨c.uX, c.uZ, π.symm c.s, c.v, c.rX, c.rZ⟩
  left_inv c := by cases c; simp
  right_inv c := by cases c; simp

/-- Decode the explicit seed into the fixed enumeration used by the legacy
QLD question type. No program needs to evaluate this mathematical relabelling. -/
def decode (π : F ≃ F) (t : Ty) (x : Coord m → F) : Question F m :=
  let c := contentPermutation π (vectorContent x)
  match t with
  | .point W => .point W (c.pt W)
  | .aline W => .aline W (c.pt W) c.s
  | .dline W => .dline W (c.pt W) c.s c.v
  | .pauli W => .pauli W
  | .pairB W => .pairB W c.omega
  | .pair => .pair c.omega
  | .con i => .con i c.omega
  | .var j => .var j c.omega

variable [NeZero m]

/-- Literal equality of the full decoded questions, not merely equality of
the chosen direction index. -/
theorem decode_presentation (hm : m ∣ Fintype.card F) (χ : F → Fin m) (π : F ≃ F)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s) (t : Ty) (c : Content F m) :
    decode π t ((presentation χ t).eval (contentVector c)) =
      (contentPermutation π c).question hm t := by
  cases t <;> (try cases ‹Bas›) <;>
    simp only [decode, presentation, seedMap, secondMap, finalMap,
      CL.CLFun.eval, CL.RegLinear.zero_apply, CL.RegLinear.id_apply,
      pointMap_apply, directionMap_apply, Pi.add_apply, Pi.zero_apply,
      vectorContent, contentPermutation, Equiv.coe_fn_mk,
      Content.question, Content.pt, Content.omega, LIDT.CL.rep, hχ]
  all_goals
    simp [CL.proj_apply, seedSet, directionSet, finalSet, contentVector]
  all_goals constructor <;> rfl

def samplePermutation (π : F ≃ F) : Sample F m ≃ (TyEdge × (Coord m → F)) :=
  Equiv.prodCongr (Equiv.refl _) ((contentPermutation π).symm.trans contentEquiv)

section Binary
variable [Algebra (ZMod 2) F] {t : ℕ}

def binaryPresentation (χ : F → Fin m) (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) :
    CL.CLFun (ZMod 2) (Fin ((3 * m + 3) * t)) 3 :=
  ((presentation χ T).downsize b).reindex (binaryCoordEquiv m t)

theorem binaryPresentation_exactlyOn (χ : F → Fin m)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) :
    (binaryPresentation χ b T).ExactlyOn univ := by
  have h := ((presentation_exactlyOn χ T).downsize b).reindex (binaryCoordEquiv m t)
  simpa only [binaryPresentation, Finset.univ_product_univ, Finset.map_univ_equiv] using h

theorem binaryPresentation_eval (χ : F → Fin m)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (x : Coord m → F) :
    (binaryPresentation χ b T).eval (binaryVectorEquiv b x) =
      binaryVectorEquiv b ((presentation χ T).eval x) := by
  change (((presentation χ T).downsize b).reindex (binaryCoordEquiv m t)).eval
    (CL.reindexEquiv (binaryCoordEquiv m t) (CL.downsizeEquiv b x)) = _
  rw [CL.CLFun.eval_reindex, CL.CLFun.eval_downsize]
  rfl

def binaryDecode (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (T : Ty) (x : Fin ((3 * m + 3) * t) → ZMod 2) : Question F m :=
  decode π T ((binaryVectorEquiv b).symm x)

theorem binaryDecode_presentation (hm : m ∣ Fintype.card F) (χ : F → Fin m) (π : F ≃ F)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (c : Content F m) :
    binaryDecode π b T ((binaryPresentation χ b T).eval
      (binaryVectorEquiv b (contentVector c))) = (contentPermutation π c).question hm T := by
  rw [binaryPresentation_eval]
  unfold binaryDecode
  rw [LinearEquiv.symm_apply_apply, decode_presentation hm χ π hχ]

def binarySamplePermutation (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F) :
    Sample F m ≃ (TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2)) :=
  (samplePermutation π).trans (Equiv.prodCongr (Equiv.refl _) (binaryVectorEquiv b).toEquiv)

theorem qldGame_mu_binaryPresentation {d : ℕ}
    (hm : m ∣ Fintype.card F) (χ : F → Fin m) (π : F ≃ F)
    (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (b : Module.Basis (Fin t) (ZMod 2) F) (x y : Question F m) :
    (qldGame (d := d) hm).μ x y =
      SampledGame.dist
        (fun p : TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2) =>
          binaryDecode π b p.1.val.1 ((binaryPresentation χ b p.1.val.1).eval p.2))
        (fun p : TyEdge × (Fin ((3 * m + 3) * t) → ZMod 2) =>
          binaryDecode π b p.1.val.2 ((binaryPresentation χ b p.1.val.2).eval p.2)) x y := by
  change (∑ p : Sample F m, (Fintype.card (Sample F m) : ℝ)⁻¹ *
    if (p.2.question hm p.1.val.1, p.2.question hm p.1.val.2) = (x, y)
      then 1 else 0) = _
  unfold SampledGame.dist
  rw [← Finset.mul_sum, Fintype.card_congr (binarySamplePermutation (m := m) π b)]
  congr 1
  refine Fintype.sum_equiv (binarySamplePermutation π b) _ _ fun p => ?_
  simp only [binarySamplePermutation, samplePermutation, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.trans_apply, contentEquiv, Equiv.coe_fn_mk,
    LinearEquiv.coe_toEquiv, binaryDecode_presentation hm χ π hχ,
    Equiv.apply_symm_apply]
end Binary

/-- The concrete permutation from canonical bit rank to the legacy numbering. -/
def seedPermutation {k : ℕ} (E : SAT.BinField k) : E.carrier ≃ E.carrier :=
  ((fieldEnumeration E).trans (finCongr E.card_carrier.symm)).trans
    (Fintype.equivFin E.carrier).symm

theorem seedPermutation_rank {k : ℕ} (E : SAT.BinField k) (s : E.carrier) :
    (Fintype.equivFin E.carrier (seedPermutation E s)).val = (fieldIndex E s).val := by
  simp [seedPermutation, fieldEnumeration]

/-- The arbitrary legacy enumeration appears only in the seed relabelling.
The branch chosen by the actual presentation is computed by `selectorProg`. -/
theorem chi_seedPermutation {k : ℕ} (E : SAT.BinField k) (j : ℕ) (hj : j ≤ k)
    (hm : 2 ^ j ∣ Fintype.card E.carrier) (s : E.carrier) :
    LIDT.CL.chi hm (seedPermutation E s) = selector E j hj s := by
  apply Fin.ext
  change (Fintype.equivFin E.carrier (seedPermutation E s)).val /
    (Fintype.card E.carrier / 2 ^ j) = (fieldIndex E s).val / 2 ^ (k - j)
  rw [seedPermutation_rank, E.card_carrier]
  have he : 2 ^ k / 2 ^ j = 2 ^ (k - j) := by
    conv_lhs => rw [show k = j + (k - j) by omega, pow_add]
    simp
  rw [he]

theorem dyadic_divides {k : ℕ} (E : SAT.BinField k) (j : ℕ) (hj : j ≤ k) :
    2 ^ j ∣ Fintype.card E.carrier := by
  rw [E.card_carrier]
  refine ⟨2 ^ (k - j), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le hj]

/-- The instantiated explicit sampler has the actual legacy QLD law. The
selector correspondence has been proved, rather than supplied as a premise. -/
theorem qldGame_mu_selector_binary {k j : ℕ} (E : SAT.BinField k) (hj : j ≤ k)
    [Algebra (ZMod 2) E.carrier] {t d : ℕ}
    (b : Module.Basis (Fin t) (ZMod 2) E.carrier)
    (x y : Question E.carrier (2 ^ j)) :
    (qldGame (d := d) (dyadic_divides E j hj)).μ x y =
      SampledGame.dist
        (fun p : TyEdge × (Fin ((3 * 2 ^ j + 3) * t) → ZMod 2) =>
          binaryDecode (seedPermutation E) b p.1.val.1
            ((binaryPresentation (selector E j hj) b p.1.val.1).eval p.2))
        (fun p : TyEdge × (Fin ((3 * 2 ^ j + 3) * t) → ZMod 2) =>
          binaryDecode (seedPermutation E) b p.1.val.2
            ((binaryPresentation (selector E j hj) b p.1.val.2).eval p.2)) x y :=
  qldGame_mu_binaryPresentation (dyadic_divides E j hj) (selector E j hj)
    (seedPermutation E) (chi_seedPermutation E j hj _) b x y

end MIPRE.QLD.PauliCL.ExplicitSeed
end

end

/- MIPRE.Background.QLD.CLExplicitTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Equivalences between explicit and legacy Pauli question contents

Only line questions carry the seed. Permuting that coordinate on their raw
contents gives a genuine equivalence, including contents outside the support
of the sampler. The same permutation of the shared random seed intertwines
all twenty-six sampled question maps simultaneously.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL.ExplicitSeed
open Finset Classical
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- Change the field seed coordinate and leave every other coordinate intact. -/
def vectorPermutation (π : F ≃ F) : (Coord m → F) ≃ (Coord m → F) :=
  contentEquiv.symm.trans ((contentPermutation π).trans contentEquiv)

theorem vectorPermutation_content (π : F ≃ F) (c : Content F m) :
    vectorPermutation π (contentVector c) = contentVector (contentPermutation π c) := by
  change contentEquiv (contentPermutation π (contentEquiv.symm (contentEquiv c))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Raw output-question equivalence; only the two line families retain a seed. -/
def outputPermutation (π : F ≃ F) : Ty → ((Coord m → F) ≃ (Coord m → F))
  | .aline _ | .dline _ => vectorPermutation π
  | _ => Equiv.refl _

theorem questionOfVector_outputPermutation (π : F ≃ F) (T : Ty) (x : Coord m → F) :
    questionOfVector T (outputPermutation π T x) = decode π T x := by
  cases T <;> (try cases ‹Bas›) <;> rfl

variable [NeZero m]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem outputPermutation_presentation (hm : m ∣ Fintype.card F)
    (χ : F → Fin m) (π : F ≃ F) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (T : Ty) (c : Content F m) :
    outputPermutation π T ((presentation χ T).eval (contentVector c)) =
      (PauliCL.presentation hm T).eval (contentVector (contentPermutation π c)) := by
  cases T <;> (try cases ‹Bas›) <;>
    simp +instances only [outputPermutation, vectorPermutation, contentEquiv, contentPermutation,
      presentation, PauliCL.presentation, seedMap, secondMap, PauliCL.secondMap,
      finalMap, PauliCL.finalMap, CL.CLFun.eval, CL.RegLinear.zero_apply,
      CL.RegLinear.id_apply, pointMap_apply, directionMap_apply, Pi.add_apply, Pi.zero_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk, vectorContent]
  all_goals
    funext i
    cases i <;> (try cases ‹Bas›) <;>
      simp +instances only [CL.RegLinear.instFunLikeForall, contentVector, vectorContent,
        pointMap, directionMap, Pi.add_apply, Pi.zero_apply, LinearMap.id_apply] <;>
      simp +instances [CL.proj_apply, seedSet, directionSet, finalSet, contentVector, vectorContent,
        pointMap, directionMap, hχ]

section Binary
variable [Algebra (ZMod 2) F] {t : ℕ}

/-- Raw binary output-question equivalence, in the supplied basis. -/
def binaryOutputPermutation (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (T : Ty) : (Fin ((3*m+3)*t) → ZMod 2) ≃ (Fin ((3*m+3)*t) → ZMod 2) :=
  (binaryVectorEquiv b).toEquiv.symm.trans
    ((outputPermutation π T).trans (binaryVectorEquiv b).toEquiv)

/-- The corresponding permutation of the common binary random content. -/
def binarySeedPermutation (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F) :
    (Fin ((3*m+3)*t) → ZMod 2) ≃ (Fin ((3*m+3)*t) → ZMod 2) :=
  (binaryVectorEquiv b).toEquiv.symm.trans
    ((vectorPermutation π).trans (binaryVectorEquiv b).toEquiv)

theorem binaryQuestion_outputPermutation (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty) (x : Fin ((3*m+3)*t) → ZMod 2) :
    binaryQuestion b T (binaryOutputPermutation π b T x) = binaryDecode π b T x := by
  change questionOfVector T ((binaryVectorEquiv b).symm
    (binaryVectorEquiv b (outputPermutation π T ((binaryVectorEquiv b).symm x)))) = _
  rw [LinearEquiv.symm_apply_apply, questionOfVector_outputPermutation]
  rfl

theorem binaryOutputPermutation_presentation (hm : m ∣ Fintype.card F)
    (χ : F → Fin m) (π : F ≃ F) (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
    (b : Module.Basis (Fin t) (ZMod 2) F) (T : Ty)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    binaryOutputPermutation π b T ((binaryPresentation χ b T).eval x) =
      (PauliCL.binaryPresentation hm b T).eval (binarySeedPermutation π b x) := by
  obtain ⟨v, rfl⟩ := (binaryVectorEquiv (m := m) b).surjective x
  obtain ⟨c, rfl⟩ := (contentEquiv (F := F) (m := m)).surjective v
  rw [binaryPresentation_eval]
  change binaryVectorEquiv b (outputPermutation π T
    ((binaryVectorEquiv b).symm (binaryVectorEquiv b
      ((presentation χ T).eval (contentVector c))))) =
    (PauliCL.binaryPresentation hm b T).eval
      (binaryVectorEquiv b (vectorPermutation π
        ((binaryVectorEquiv b).symm (binaryVectorEquiv b (contentVector c)))))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    vectorPermutation_content, PauliCL.binaryPresentation_eval,
    outputPermutation_presentation hm χ π hχ]

@[simp] theorem binaryOutputPermutation_pauli (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (W : Bas)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    binaryOutputPermutation π b (.pauli W) x = x :=
  (binaryVectorEquiv b).apply_symm_apply x

end Binary
end MIPRE.QLD.PauliCL.ExplicitSeed

end
end


