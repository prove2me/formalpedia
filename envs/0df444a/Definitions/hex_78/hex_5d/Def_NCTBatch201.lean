-- Prove2me | Definitions.hex_78.hex_5d.Def_NCTBatch201
-- name    : NCTBatch201
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:45:57.603192+00:00
-- url     : https://prove2.me/theorems/785df6f6-c0be-50b5-b36e-cf378a7193ec
-- title:
--   Exact Pauli measurements at arbitrary probes
-- statement:
--   The probe equations extend the measurement comparison to general points. The swap estimates bound the discrepancy between the extracted measurement and the desired action of the Pauli operators.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/Dummy.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.ChainProbe, MIPRE.Background.QLD.SwapEndgame, MIPRE.Background.QLD.PauliFactorPrograms, MIPRE.Background.QLD.Mirror, MIPRE.Background.QLD.PauliArithmeticPrograms.

import Definitions.hex_c5.hex_38.Def_NCTBatch195
import Definitions.hex_ed.hex_dc.Def_NCTBatch105
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_10.hex_86.Def_NCTBatch093
import Definitions.hex_10.hex_2a.Def_NCTBatch077
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_d3.hex_28.Def_NCTBatch196
import Definitions.hex_97.hex_c7.Def_NCTBatch166
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_fc.hex_fb.Def_NCTBatch037

/- MIPRE.Background.QLD.ChainProbe -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The exact Pauli measurement at an arbitrary probe

`lem:qld-exact-paulis` gives `M~^{W, ind_m(u)}`, the exact Pauli measurement at the low-degree
encoding of a *point*. `lem:qld-pauli-selfcons` --- the self-consistency the swap isometry's item 1
needs --- is stated at a **uniform** `u-tilde` in `F_q^M`, and that is not a point's encoding: the
encodings are a tiny subset of `F_q^M`. Getting the two confused is the omission that created that
node in the first place, so the two probes are kept apart here by name.

`mTildeAnc` is the measurement at an arbitrary probe. Nothing about it is new --- the generic
`mTilde` of `ExactPauli.lean` already takes the probe as an argument, and `mTildeAt` is its value
at `indVec u` --- but the chain of `lem:qld-pauli-selfcons` runs at a probe that is not of that
form, and every statement it makes has to be available there. `mTildeAt_eq_mTildeAnc` is the one
place the two meet.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The pair measurement is the
`SA` of a `SimulPair M S K ι δ`, a projective measurement in the first algebra `𝒜'` of the model
`K`, so `mTildeAnc` is, as `mTildeAt` is, a matrix over `𝒜'` on the register `Anc F m` (register
outer, `smulKron`): projective in the sense of `IsPVMIn`, and conjugated by the swap unitary
`swapA` and its adjoint `star swapA` to the bare syndrome projector `smulKron 1 (syn …)`.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

section Probe

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

set_option linter.unusedSectionVars false

namespace SimulPair

variable (P : SimulPair M S K ι δ)

/-- **The paper's `M~^{W, u-tilde}_a` at an arbitrary probe**: a matrix over `K`'s first algebra on
the register. `mTildeAt` is this at `ind_m(u)`. -/
def mTildeAnc (W : Bas) (v : Anc F m) (a : F) : Matrix (Anc F m) (Anc F m) 𝒜' :=
  mTilde P.SA.op (PolyPair.proj W) cubeData (weylOf W) v a

/-- It is a projective measurement, at every probe. -/
theorem isPVM_mTildeAnc [StarModule ℂ 𝒜'] (W : Bas) (v : Anc F m) :
    IsPVMIn (P.mTildeAnc W v) :=
  isPVM_mTilde P.SA_proj (PolyPair.proj W) cubeData (isWeylFamily_weylOf W) v

/-- **At a point's encoding it is the measurement `lem:qld-exact-paulis` speaks of.** The only
place the two probes meet. -/
theorem mTildeAt_eq_mTildeAnc (W : Bas) (u : Point F m) :
    P.mTildeAt W u = P.mTildeAnc W (indVec u) := rfl

/-- **Display `eq:qld-unitary-6` at an arbitrary probe.** Conjugation by the swap unitary strips
the pair measurement off the exact Pauli measurement whatever the probe, since the cancellation is
between the outcome's shift and the conjugation's, and both are written with the same pairing. -/
theorem swapU_conj_mTildeAnc [StarModule ℂ 𝒜'] (W : Bas) (v : Anc F m) (a : F) :
    P.swapA * P.mTildeAnc W v a * star P.swapA = smulKron 1 (syn (weylOf W) v a) := by
  rw [SimulPair.swapA, SimulPair.mTildeAnc]
  cases W with
  | X => exact swapU_conj_mTilde_X P.SA_proj v a
  | Z => exact swapU_conj_mTilde_Z P.SA_proj v a

end SimulPair

end Probe

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.SwapEndgame -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The endgame of `lem:qld-swap` item 2

Item 1 produces a product state `|aux> (x) |EPR_q>^M` close to the conjugated padded state
(`exists_auxVec_close`). Item 2's endgame computes against that product state and transports the
answer back. This file is the part of that computation that is about the product state itself.

## What an operator on the ancilla pair does to a product state

`auxVec aux` is a product: one factor is the maximally entangled pair, the other is arbitrary. So
an operator acting on the pair alone acts on the pair's factor and leaves the other, and two
operators that agree on `|EPR_q>` agree on the whole product. That is the last line of display
`eq:qld-unitary-7`, where a generalized Pauli's spectral projector is moved from one half of the
pair to the other: the projectors are symmetric matrices, so `stateVec_epr_proj` moves them across
the pair, and `mulVec_auxVec_congr` carries that to the product state.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The product state is
`auxVec aux`, a vector of the `ℓ²` sum `Ampl (T x T) H` for a vector `aux` of an arbitrary complex
Hilbert space `H`, and a matrix of scalars on the pair acts on it as `regAct`
(`MIPRE/Foundations/EPRContraction.lean`); in a register model, whose state is such a product, the
transport across the pair is the mirror identity `reg_mirror`. The endgame's arithmetic is stated in
a state model (`sum_snorm_sq_sub_le_of_agree`) and its Schwartz--Zippel step in a bipartite model
(`sum_uniform_bornProb_fibre_le`), with the matrix constants. Item 1's cut is the register model
`tgt` of `MIPRE/Background/QLD/PhysModel.lean`, into which the physical registers are regrouped by
the local isometry `unassoc`, with no reindexing of the players' spaces: the matrix regrouping
`endEquiv`, its state `endVec` and its reindexing lemma are gone, and what they were for --- the
norm and the Born probabilities of a regrouped vector --- is read off `unassoc` (`endVec_unit`,
`qform_endVec`). The twirl's expectation on any vector of `Ampl (T x T) H` is the uniform average of
the per-probe ones (`qform_bOp_twirl`).
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.Weyl OperatorMatrix
open scoped Kronecker ComplexOrder MatrixOrder InnerProductSpace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

/-! ## An operator on the ancilla pair, against the product state -/

section Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An operator on the ancilla pair acts on the pair's factor of the product and leaves the
auxiliary vector.** One component computation. -/
theorem bOp_mulVec_auxVec (aux : H) (P : Matrix ((n → F) × (n → F)) ((n → F) × (n → F)) ℂ)
    (t : (n → F) × (n → F)) :
    regAct P (auxVec (F := F) (n := n) aux) t = (P *ᵥ epr (F := F) (n := n)) t • aux := by
  rw [auxVec, regAct_toLp_smul, PiLp.toLp_apply]

/-- **Two operators that agree on the entangled pair agree on the product state.** -/
theorem mulVec_auxVec_congr (aux : H)
    {P Q : Matrix ((n → F) × (n → F)) ((n → F) × (n → F)) ℂ}
    (h : P *ᵥ (epr (F := F) (n := n)) = Q *ᵥ epr) :
    regAct P (auxVec (F := F) (n := n) aux) = regAct Q (auxVec (F := F) (n := n) aux) := by
  rw [auxVec, regAct_toLp_smul, regAct_toLp_smul, h]

/-- **Display `eq:qld-unitary-7`'s last line, on the product state.** A generalized Pauli's
spectral projector moves from one half of the entangled pair to the other at no cost: the
projectors are symmetric, being real Fourier averages of a symmetric family. -/
theorem mulVec_auxVec_proj (aux : H) {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (e : n → F) :
    regAct (proj w e ⊗ₖ (1 : Matrix (n → F) (n → F) ℂ)) (auxVec (F := F) (n := n) aux)
      = regAct ((1 : Matrix (n → F) (n → F) ℂ) ⊗ₖ proj w e) (auxVec (F := F) (n := n) aux) :=
  mulVec_auxVec_congr aux (congrArg WithLp.ofLp (stateVec_epr_proj hw e))

/-- **And so does a syndrome projector**, being a sum of spectral projectors over a level set. -/
theorem mulVec_auxVec_syn (aux : H) {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (v : n → F) (a : F) :
    regAct (syn w v a ⊗ₖ (1 : Matrix (n → F) (n → F) ℂ)) (auxVec (F := F) (n := n) aux)
      = regAct ((1 : Matrix (n → F) (n → F) ℂ) ⊗ₖ syn w v a) (auxVec (F := F) (n := n) aux) :=
  mulVec_auxVec_congr aux (congrArg WithLp.ofLp (stateVec_epr_syn hw v a))

end Aux

/-! ## The endgame, as arithmetic

Everything after display `eq:qld-unitary-7` is a lower bound on one number: the agreement of the
conjugated Pauli measurement with the bare ancilla family on the product state. The deviation the
lemma asks about is twice its deficit, and no more. -/

section Arithmetic

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] {Λ : Type*} [Fintype Λ]
  [DecidableEq Λ]

/-- **Display `eq:qld-unitary-7`, read as a bound.** Once the agreement of two projective families
on one party is at least `1 - c`, their summed deviation is at most `2c`. -/
theorem sum_snorm_sq_sub_le_of_agree {M : StateModel 𝒞} (hM : ‖M.ψ‖ = 1) {A T : Λ → 𝒞}
    (hA : IsPVMIn A) (hT : IsPVMIn T) {c : ℝ} (hagree : 1 - c ≤ ∑ h, M.qform (A h * T h)) :
    ∑ h, M.snorm (A h - T h) ^ 2 ≤ 2 * c := by
  rw [sum_snorm_sq_sub_eq_two_sub hM hA hT]
  linarith

end Arithmetic

/-! ## Display `eq:qld-unitary-8`: coarse-graining raises the agreement by at most `md/q`

The chain reads the two families at the *value* of the encoding at the sampled point rather than at
the full outcome. That can only add agreeing pairs, and the pairs it adds are the distinct ones
whose encodings collide there --- which is Schwartz--Zippel, already packaged as
`sum_uniform_agree_bornProb_le`. -/

section Coarse

open MIPRE.LIDT MIPRE.LowDegree

variable {m d : ℕ} [NeZero m] {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
  [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **Display `eq:qld-unitary-8`.** For two projective families of the two players, indexed
injectively by low-individual-degree polynomials, the agreement of their coarse-grainings by the
value at a uniform point exceeds their own agreement by at most `md/q`. -/
theorem sum_uniform_bornProb_fibre_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1)
    {A : Λ → 𝒜} {T : Λ → ℬ} (hA : IsPVMIn A) (hT : IsPVMIn T)
    {enc : Λ → LowIndDegPoly (F := F) (m := m) (d := d)}
    (hinj : ∀ h h' : Λ, h ≠ h' → (enc h).toMv ≠ (enc h').toMv) :
    ∑ u, uniform (Point F m) u * ∑ a : F,
        M.bornProb (∑ h ∈ univ.filter fun h => (enc h).eval u = a, A h)
          (∑ h ∈ univ.filter fun h => (enc h).eval u = a, T h)
      ≤ (∑ h, M.bornProb (A h) (T h)) + (m : ℝ) * d / Fintype.card F := by
  classical
  -- the agreeing pairs at `u`, fibred by the common value
  have hset : ∀ (u : Point F m) (a : F),
      (univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u).filter
          (fun p => (enc p.1).eval u = a)
        = (univ.filter fun h => (enc h).eval u = a) ×ˢ
          (univ.filter fun h => (enc h).eval u = a) := by
    intro u a
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨hagree, ha⟩
      exact ⟨ha, hagree ▸ ha⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans h2.symm, h1⟩
  -- at each `u`, the coarse agreement is the sum over agreeing pairs
  have hu : ∀ u : Point F m, (∑ a : F,
        M.bornProb (∑ h ∈ univ.filter fun h => (enc h).eval u = a, A h)
          (∑ h ∈ univ.filter fun h => (enc h).eval u = a, T h))
      = ∑ p ∈ univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u,
          M.bornProb (A p.1) (T p.2) := by
    intro u
    rw [← Finset.sum_fiberwise (univ.filter fun p : Λ × Λ =>
      (enc p.1).eval u = (enc p.2).eval u) (fun p => (enc p.1).eval u)
      fun p => M.bornProb (A p.1) (T p.2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [M.bornProb_sum_sum, hset u a, Finset.sum_product]
  -- and that sum splits into its diagonal and the off-diagonal Schwartz--Zippel mass
  have hsplit : ∀ u : Point F m,
      (∑ p ∈ univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u,
          M.bornProb (A p.1) (T p.2))
        = (∑ h, M.bornProb (A h) (T h))
          + ∑ p ∈ univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u,
              (if p.1 = p.2 then (0 : ℝ) else M.bornProb (A p.1) (T p.2)) := by
    intro u
    rw [show (∑ p ∈ univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u,
          M.bornProb (A p.1) (T p.2))
        = ∑ p ∈ univ.filter fun p : Λ × Λ => (enc p.1).eval u = (enc p.2).eval u,
            ((if p.1 = p.2 then M.bornProb (A p.1) (T p.2) else 0)
              + (if p.1 = p.2 then (0 : ℝ) else M.bornProb (A p.1) (T p.2))) from
      Finset.sum_congr rfl fun p _ => by split_ifs <;> ring, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h (fun h' _ hh' => by simp [Ne.symm hh']) fun hmem =>
      absurd (mem_univ h) hmem]
    simp
  rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [hu u, hsplit u],
    Finset.sum_congr rfl fun u (_ : u ∈ univ) =>
      mul_add (uniform (Point F m) u) _ _, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_uniform_eq_one (Point F m), one_mul]
  linarith [sum_uniform_agree_bornProb_le hM hA hT hinj]

end Coarse

/-! ## Item 1's cut, as a regrouping

`exists_auxVec_close` reads the state along a cut of its own: the two parties' non-ancilla
registers as one space, their two far halves `A''`, `B''` adjacent as one register. The physical
state groups the registers by party, `(A'', (Ea, A'))` against `(B'', (Eb, B'))`, so the two are a
regrouping of the finite registers apart: item 1's cut is the register model `tgt` (the extension
of the strategy's model by the padded registers `((Ea, A'), (Eb, B'))`, with the EPR register
`(A'', B'')` outside), and `unassoc` regroups the physical model into it --- moving both far halves
out of the party grouping, where the first cut moved one across it.

Nothing here is an estimate. It is what the threading of item 2 has to say before any of the
endgame's steps can be pointed at the same vector. -/

section EndCut

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {m d K : ℕ} {N : BipartiteModel 𝒞 𝒜 ℬ}

omit [Algebra (ZMod 2) F] in
/-- **A regrouped unit vector is a unit vector**: `unassoc` is isometric. -/
theorem endVec_unit {φ : (phys I F m d N K).H} (hφ : ‖φ‖ = 1) :
    ‖(unassoc I F m d N K).W φ‖ = 1 := by
  rw [LinearIsometry.norm_map, hφ]

omit [Algebra (ZMod 2) F] in
/-- **The same Born probability, read on the two cuts.** A product of an operator of each player of
item 1's cut, on a vector regrouped by `unassoc`, has the expectation the two regrouped-back
operators have on the vector itself in the physical model: each player's operator is a block matrix
over that player's far half, and `compHom` flattens it onto the player's physical registers. -/
theorem qform_endVec (φ : (phys I F m d N K).H)
    (X : Matrix I I (Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) 𝒜))
    (Y : Matrix I I (Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) ℬ)) :
    ((tgt I F m d N K).withState ((unassoc I F m d N K).W φ)).bornProb X Y
      = ((phys I F m d N K).withState φ).bornProb (compHom X) (compHom Y) := by
  have h := (unassoc I F m d N K).intertwine (compHom X) (compHom Y) φ
  rw [unassoc_ΦA, unassoc_ΦB, uncompHom_compHom, uncompHom_compHom] at h
  show (⟪(unassoc I F m d N K).W φ, (tgt I F m d N K).π
      ((tgt I F m d N K).πA X * (tgt I F m d N K).πB Y) ((unassoc I F m d N K).W φ)⟫_ℂ).re
    = (⟪φ, (phys I F m d N K).π ((phys I F m d N K).πA (compHom X)
      * (phys I F m d N K).πB (compHom Y)) φ⟫_ℂ).re
  rw [h, LinearIsometry.inner_map_map]

end EndCut

/-! ## The twirl, as an average over probes

Item 1 asks for a near-invariance of the state under the Weyl twirl on its two ancilla halves.
What `lem:qld-pauli-selfcons` supplies is an agreement of the two parties' exact Pauli observables
averaged over a *uniform* probe. The twirl is by definition that average, so the two statements are
one rewriting apart --- which is the edge the blueprint's dependency graph was missing, made
explicit. -/

section Twirl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Field F] [Algebra (ZMod 2) F] in
/-- **The twirl's expectation is the uniform average of the per-probe ones**, on any vector of
`Ampl (T x T) H`. -/
theorem qform_bOp_twirl (θ : Ampl ((n → F) × (n → F)) H)
    (w : (n → F) → Matrix (n → F) (n → F) ℂ) :
    Op.qform θ (regAct (twirl w))
      = ∑ u, uniform (n → F) u * Op.qform θ (regAct (w u ⊗ₖ w u)) := by
  have hsc : ((Fintype.card (n → F) : ℂ))⁻¹ = ((((Fintype.card (n → F) : ℝ))⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [regAct_twirl, hsc, Op.qform_smul_real, Op.qform_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => rfl

end Twirl

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PauliFactorPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact factor masks for the binary Pauli sampler

The factor program is independent of the field basis and the question type.
Its masks are the actual downsized, numbered factors on every binary prefix.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Cost Introspection.PauliStageProgram

def factorFlag {m : ℕ} (r : ℕ) : Coord m → Bool
  | .point _ _ | .scalar _ => decide (r = 3)
  | .seed => decide (r = 1)
  | .direction _ => decide (r = 2)

theorem bits_getD_append (a b : BitStr) (i : ℕ) :
    (a ++ b).getD i false = if i < a.length then a.getD i false else b.getD (i - a.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs <;> rfl

theorem bits_getD_replicate (n : ℕ) (b : Bool) (i : ℕ) :
    (List.replicate n b).getD i false = if i < n then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem factorFlags_getD (m r : ℕ) (c : Coord m) :
    (factorFlags m r).getD (coordNumbering m c).val false = factorFlag r c := by
  cases c with
  | point W i =>
    cases W <;>
      simp only [factorFlags, factorFlag, coordNumbering_point_X, coordNumbering_point_Z,
        bits_getD_append, bits_getD_replicate, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
    all_goals split_ifs <;> simp_all <;> omega
  | seed =>
    simp only [factorFlags, factorFlag, coordNumbering_seed,
      bits_getD_append, bits_getD_replicate, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    split_ifs <;> simp_all <;> omega
  | direction i =>
    simp only [factorFlags, factorFlag, coordNumbering_direction,
      bits_getD_append, bits_getD_replicate, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    split_ifs <;> simp_all <;> omega
  | scalar W =>
    cases W <;>
      simp only [factorFlags, factorFlag, coordNumbering_scalar_X, coordNumbering_scalar_Z,
        bits_getD_append, bits_getD_replicate, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
    all_goals split_ifs <;> simp_all <;> try omega
    all_goals simp [show m + m + 1 + m = 3 * m + 1 by omega]

theorem factorFlags_ofFn (m r : ℕ) :
    factorFlags m r = List.ofFn (fun i => factorFlag r ((coordNumbering m).symm i)) := by
  apply List.ext_getElem
  · simp [factorFlags_length]
  · intro i hi hj
    have hin : i < 3 * m + 3 := by simpa only [factorFlags_length] using hi
    have he := factorFlags_getD m r ((coordNumbering m).symm ⟨i, hin⟩)
    simpa only [Equiv.apply_symm_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn] using he

theorem indicatorBits_binaryRegister {m k : ℕ} (S : Finset (Coord m)) :
    CL.indicatorBits ((S ×ˢ (Finset.univ : Finset (Fin k))).map
      (binaryCoordEquiv m k).toEmbedding) =
      (List.ofFn (fun i : Fin (3 * m + 3) =>
        List.replicate k (decide ((coordNumbering m).symm i ∈ S)))).flatten := by
  unfold CL.indicatorBits
  rw [CL.ofFn_eq_flatten_blocks]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [← List.ofFn_const]
  apply congrArg List.ofFn
  funext j
  have he : binaryCoordEquiv m k ((coordNumbering m).symm i, j) = finProdFinEquiv (i, j) := by
    simp [binaryCoordEquiv]
  rw [← he]
  simp

section FieldFactors
variable {F : Type*} [Field F] {m : ℕ}

theorem presentation_factor_one (χ : F → Fin m) (T : Ty) (u : Coord m → F) :
    (ExplicitSeed.presentation χ T).factorOfPrefix 0 u = seedSet m := rfl

theorem presentation_factor_two (χ : F → Fin m) (T : Ty) (u : Coord m → F) :
    (ExplicitSeed.presentation χ T).factorOfPrefix 1 u = directionSet m := rfl

theorem presentation_factor_three (χ : F → Fin m) (T : Ty) (u : Coord m → F) :
    (ExplicitSeed.presentation χ T).factorOfPrefix 2 u = finalSet m := rfl

theorem factorFlag_mem (χ : F → Fin m) (T : Ty) (u : Coord m → F)
    (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (c : Coord m) :
    factorFlag r c = decide (c ∈ (ExplicitSeed.presentation χ T).factorOfPrefix (r - 1) u) := by
  interval_cases r <;> cases c <;>
    simp [factorFlag, presentation_factor_one, presentation_factor_two,
      presentation_factor_three, seedSet, directionSet, finalSet]
end FieldFactors

theorem binaryPresentation_factor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} [NeZero m]
    (χ : F → Fin m) (b : Module.Basis (Fin k) (ZMod 2) F) (T : Ty)
    (r : ℕ) (u : Coord m → F) :
    (ExplicitSeed.binaryPresentation χ b T).factorOfPrefix r (binaryVectorEquiv b u) =
      (((ExplicitSeed.presentation χ T).factorOfPrefix r u) ×ˢ (Finset.univ : Finset (Fin k))).map
        (binaryCoordEquiv m k).toEmbedding := by
  change (((ExplicitSeed.presentation χ T).downsize b).reindex (binaryCoordEquiv m k)).factorOfPrefix r
    (CL.reindexEquiv (binaryCoordEquiv m k) (CL.downsizeEquiv b u)) = _
  rw [CL.CLFun.factorOfPrefix_reindex, CL.CLFun.factorOfPrefix_downsize]

/-- Exact correctness for every type, every legal stage, every binary prefix,
and any chosen field basis. No prefix validity assumption is needed. -/
theorem factorBits_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} [NeZero m]
    (χ : F → Fin m) (b : Module.Basis (Fin k) (ZMod 2) F) (T : Ty)
    (j r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u : Fin ((3 * m + 3) * k) → ZMod 2) :
    factorBits ((unary k, unary j, unary m), r) =
      CL.indicatorBits ((ExplicitSeed.binaryPresentation χ b T).factorOfPrefix (r - 1) u) := by
  obtain ⟨v, rfl⟩ := (binaryVectorEquiv (m := m) b).surjective u
  rw [factorBits_apply, length_unary, length_unary, factorFlags_ofFn,
    binaryPresentation_factor, indicatorBits_binaryRegister, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [factorFlag_mem χ T v r hr1 hr3]

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.Mirror -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The second cut, and why it is a second `SimulPair`

`lem:qld-pauli-selfcons` and `lem:qld-swap` both compare *Alice's* exact Pauli object with *Bob's*.
Everything merged so far builds Alice's, from `SimulPair.SA`. This file supplies Bob's.

## Why `SB` is not it

The paper's `lem:qld-4-7` gives a pair measurement `S-hat` on `A A'` **and** one on `B B'`, with

* `(S-hat_{[eval_u = a]})_{A A'} ~ (M-hat^{(Point,W),u}_a)_{B A''}`,
* `(S-hat_{[eval_u = a]})_{B B'} ~ (M-hat^{(Point,W),u}_a)_{A B''}`,

and it is the second that Bob's swap unitary `V_B` conjugates by, because `V_B` acts on `B B' B''`.
`SimulPair.SB` is an operator of the second player of the first cut, whose registers are
`(A'', (B'', (Eb, B')))`, and its consistency is with Alice's expanded measurements carried along
the embedding of the register model, whose second half `A''` is the half of the pair that the
register model `M.reg (Anc F m)` gives Bob. So `SB` sits on `B A''`: it is the second party of the
*first* cut, a legitimate object (it is the symmetric equivalent `M-hat_{A A'} ~ S-hat_{B A''}` of
the first display) but not the one `V_B` is built from.

## What it is instead

`qld-commutation.tex` (`sec:expanding`, "Partitioning the registers, and symmetries") partitions
the six registers two ways --- `A A'` against `B A''`, and `B B'` against `A B''` --- and records
that every bipartite relation derived for one holds for the other with the registers changed. The
second partition is therefore not data of a new kind: it is the same kind as the first, so **the
mirror of a `SimulPair` is a `SimulPair`** --- at the exchanged players and the exchanged strategy,
over the other reading of one physical state.

`MirrorSimul` is that pair of readings, `first` and `second`. Every lemma already proved about
`SimulPair` and `CutSimul` --- `mTildeAnc`, `swapA`, `swapU_conj_mTildeAnc`,
`inconsistency_mTilde_pauli_le_of_win` --- then applies to Bob by instantiating it at `second`,
with no mirror lemma to prove. That is the whole point of the shape.

## The state, and where the second pair is

Both cuts read the **physical model** `phys (Anc F m) F m d M K`
(`MIPRE/Background/QLD/PhysModel.lean`): the strategy's model with each player's physical
registers, `(A'', (Ea, A'))` and `(B'', (Eb, B'))`, in the state that holds both pairs and the two
padding registers. The first cut `cut1 … M K` is a reading of its state model that hands `A''` to
Bob; the second cut is the first cut of the model with the players exchanged, `cut1 … M.swap K`, a
reading of the same state model --- the physical model of `M.swap` has the physical model's space,
state and representation, with the two players' algebras exchanged and the first player's
registers on the first block. So the two cuts read one state by construction, and the exchange of
the blocks of registers (`blockSwapIso`) carries every statement about the physical model of
`M.swap` to the physical model with the players exchanged.

`mTildeAnc`, which puts its Pauli register outermost, followed by `compHom`, lands on Alice's
**physical** registers `(A'', (Ea, A'))` with nothing to reindex --- and `second`'s lands on
Bob's, `(B'', (Eb, B'))`: `aliceMTilde` and `bobMTilde` are operators of the two players of the
physical model, so their cross-party deviation `selfConsGap` is well formed. It is not well formed
for any two objects built inside one `SimulPair`, which is the concrete reason both cuts are needed
at once.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The matrix structure carried
each cut's state on an explicit product of index sets (`Φ` and `Φ'`, with their padding types
`Ea`, `Eb`), the two cuts' data field by field, and a field `hmirror` saying that the two states,
each with the other cut's pair appended, are one state up to a regrouping (`mirrorVec`); the
appending and the regroupings onto the physical grouping were explicit (`sndExtVec`,
`sndPairEquiv`, `pairSwapVec`). Here the physical model holds both pairs and each cut is a reading
of it, so a `MirrorSimul` is the padding size `K` and the two pair measurements on the first cut
(`CutSimul`), of `M` at `S` and of `M.swap` at `S.swap`; it has no field saying that they read one
state, and the mirror exchanges them definitionally (`M.swap.swap` is `M` and the exchange of a
projective strategy is an involution, both by `rfl`). Bob's objects are `compHom` of the second
cut's, elements of the second player's algebra of `phys M K` as they stand, and a statement about
them proved on the physical model of `M.swap` reads on `phys M K` along `blockSwapIso`
(`phys_swap_bornProb`, `phys_swap_snorm_sum_mul`, `phys_swap_inconsistency`, ...).
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## The exchange of the blocks, as transfers

The physical model of the model with the players exchanged is the physical model with the players
exchanged, by the unitary exchanging the two blocks of registers (`blockSwapIso`), which is the
identity on the players' algebras. So an operator of the first player of `phys N.swap K` is an
operator of the second player of `phys N K`, and every quantity computed from the state is carried
over with the players exchanged. These are the transfers by which Bob's statements, proved at the
second cut, read on the physical model. -/

section BlockSwap

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {m d : ℕ} {N : BipartiteModel 𝒞 𝒜 ℬ} {K : ℕ}

/-- **A Born probability of the physical model of the exchanged players** is the Born probability
of the physical model with the two operators exchanged. -/
theorem phys_swap_bornProb (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ)
    (X : Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (phys I F m d N.swap K).bornProb Y X = (phys I F m d N K).bornProb X Y := by
  rw [← (blockSwapIso I F m d N K).bornProb_eq, blockSwapIso_ΦA, blockSwapIso_ΦB,
    BipartiteModel.bornProb_swap]

/-- **The first player's state norms of the physical model of the exchanged players** are the
second player's of the physical model. -/
theorem phys_swap_stateSqNorm (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ) :
    (phys I F m d N.swap K).stateSqNorm Y = (phys I F m d N K).swap.stateSqNorm Y := by
  rw [← (blockSwapIso I F m d N K).stateSqNorm_eq, blockSwapIso_ΦA]

/-- **The second player's state norms of the physical model of the exchanged players** are the
first player's of the physical model. -/
theorem phys_swap_swap_stateSqNorm (X : Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (phys I F m d N.swap K).swap.stateSqNorm X = (phys I F m d N K).stateSqNorm X := by
  rw [← (blockSwapIso I F m d N K).swap_stateSqNorm_eq, blockSwapIso_ΦB]
  rfl

/-- **The cross norms of the physical model of the exchanged players** are those of the physical
model, with the two operators exchanged. -/
theorem phys_swap_xSqNorm (Y : Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ)
    (X : Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (phys I F m d N.swap K).xSqNorm Y X = (phys I F m d N K).xSqNorm X Y := by
  rw [← (blockSwapIso I F m d N K).xSqNorm_eq, blockSwapIso_ΦA, blockSwapIso_ΦB,
    BipartiteModel.xSqNorm_swap]

/-- **A sum of products of the two players' operators of the physical model of the exchanged
players keeps its state norm** on the physical model, each product's factors exchanged. -/
theorem phys_swap_snorm_sum_mul {κ : Type*} (s : Finset κ)
    (Y : κ → Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ)
    (X : κ → Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (phys I F m d N.swap K).snorm
        (∑ i ∈ s, (phys I F m d N.swap K).πA (Y i) * (phys I F m d N.swap K).πB (X i))
      = (phys I F m d N K).snorm
        (∑ i ∈ s, (phys I F m d N K).πA (X i) * (phys I F m d N K).πB (Y i)) := by
  have h := (blockSwapIso I F m d N K).toLocalIsometry.snorm_sum_mul_of_W_ψ
    (blockSwapIso I F m d N K).W_ψ s Y X
  rw [← h]
  show (phys I F m d N K).snorm
      (∑ i ∈ s, (phys I F m d N K).πB (Y i) * (phys I F m d N K).πA (X i)) = _
  exact congrArg (phys I F m d N K).snorm
    (Finset.sum_congr rfl fun i _ => ((phys I F m d N K).commute (X i) (Y i)).symm.eq)

/-- **The quadratic form of a sum of products of the two players' operators** is carried over in
the same way. -/
theorem phys_swap_qform_sum_mul {κ : Type*} (s : Finset κ)
    (Y : κ → Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ)
    (X : κ → Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜) :
    (phys I F m d N.swap K).qform
        (∑ i ∈ s, (phys I F m d N.swap K).πA (Y i) * (phys I F m d N.swap K).πB (X i))
      = (phys I F m d N K).qform
        (∑ i ∈ s, (phys I F m d N K).πA (X i) * (phys I F m d N K).πB (Y i)) := by
  have h := (blockSwapIso I F m d N K).toLocalIsometry.qform_sum_mul_of_W_ψ
    (blockSwapIso I F m d N K).W_ψ s Y X
  rw [← h]
  show (phys I F m d N K).qform
      (∑ i ∈ s, (phys I F m d N K).πB (Y i) * (phys I F m d N K).πA (X i)) = _
  exact congrArg (phys I F m d N K).qform
    (Finset.sum_congr rfl fun i _ => ((phys I F m d N K).commute (X i) (Y i)).symm.eq)

/-- **The inconsistency of two families of the physical model of the exchanged players** is that
of the physical model, with the two families exchanged. -/
theorem phys_swap_inconsistency [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ] {Λ X : Type*} [Fintype Λ]
    [DecidableEq Λ] [Fintype X] (μ : X → ℝ)
    (P : X → POVMIn Λ (Matrix (PhysReg I F m d K) (PhysReg I F m d K) ℬ))
    (Q : X → POVMIn Λ (Matrix (PhysReg I F m d K) (PhysReg I F m d K) 𝒜)) :
    (phys I F m d N.swap K).inconsistency μ P Q = (phys I F m d N K).inconsistency μ Q P := by
  rw [← (blockSwapIso I F m d N K).inconsistency_eq μ (P' := P) (Q' := Q) (fun _ _ => rfl)
    (fun _ _ => rfl), BipartiteModel.inconsistency_swap]

end BlockSwap

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]

/-- **One physical state, read along both of the paper's cuts.**

For a projective strategy `S` of the Pauli basis test in a bipartite model `M`, with error `δ`: a
size `K` of the padding registers, common to the two cuts, and two simultaneous pair measurements,
one on the first cut of the physical state, `A A' Ea | B A'' Eb (B' B'')`, and one on the first cut
of the physical state of the model with the players exchanged at the exchanged strategy, which is
the paper's second cut `B B' Eb | A B'' Ea (A' A'')`. The second is the first with the players
exchanged, which is what `sec:expanding`'s symmetry paragraph licenses; both read the physical
model `phys (Anc F m) F m d M K`, so no field says that they read one state. -/
structure MirrorSimul {hm : m ∣ Fintype.card F} (M : BipartiteModel 𝒞 𝒜 ℬ)
    (S : M.ProjStrat (qldGame (d := d) hm)) (δ : ℝ) where
  /-- The size of the padding registers `Ea` and `Eb`, common to the two cuts. -/
  K : ℕ
  /-- **The first cut**: Alice's pair measurement, on `(Ea, A')` --- exactly the data stages
  4a--4c deliver. -/
  first : CutSimul M S K δ
  /-- **The second cut**, the first cut at the exchanged players and strategy: Bob's pair
  measurement, on `(Eb, B')` --- the one `V_B` is built from. Its `SA` is Bob's, so every
  construction made from `SimulPair.SA` --- `mTildeAnc` and `swapA` above all --- is Bob's when
  instantiated here. -/
  second : CutSimul M.swap (S.swap (qldGame (d := d) hm)) K δ

namespace MirrorSimul

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {δ : ℝ}

variable (Mi : MirrorSimul M S δ)

/-- **The mirror of a `MirrorSimul` is a `MirrorSimul`**, at the exchanged players and strategy,
with the two cuts exchanged. `first` and `second` give Bob's objects as a `SimulPair`, which is
enough for everything stated on one cut; this gives Bob's objects as the first player's of a
`MirrorSimul`, so every lemma about the physical model becomes Bob's by instantiating here, with
no mirror lemma to prove --- the same economy `second` buys one level down. It is definitional:
`M.swap.swap` is `M` and the exchange of a projective strategy is an involution, both by `rfl`. -/
def mirror : MirrorSimul M.swap (S.swap (qldGame (d := d) hm)) δ where
  K := Mi.K
  first := Mi.second
  second := Mi.first

@[simp] theorem mirror_K : Mi.mirror.K = Mi.K := rfl

@[simp] theorem mirror_toFirst : Mi.mirror.first = Mi.second := rfl

@[simp] theorem mirror_toSecond : Mi.mirror.second = Mi.first := rfl

theorem mirror_SA : Mi.mirror.first.SA = Mi.second.SA := rfl

/-- **The mirror is an involution, on the nose.** -/
theorem mirror_mirror : Mi.mirror.mirror = Mi := rfl

/-! ## The physical state -/

/-- **The physical state is a unit vector**: it is the state of the first cut. -/
theorem physVec_unit : ‖(phys (Anc F m) F m d M Mi.K).ψ‖ = 1 :=
  Mi.first.mVec_unit

/-- **The second cut lands on the same physical state.** The exchange of the two blocks of
registers carries the physical state of the model with the players exchanged, which the second
cut reads, to the physical state, which the first cut reads (`physE_symm`). It is what lets a
statement proved on one cut be combined with one proved on the other. -/
theorem physVec_mirror :
    (blockSwapIso (Anc F m) F m d M Mi.K).W (phys (Anc F m) F m d M.swap Mi.K).ψ
      = (phys (Anc F m) F m d M Mi.K).ψ :=
  (blockSwapIso (Anc F m) F m d M Mi.K).W_ψ

/-! ## Bob's objects, for free

Nothing below has a proof of its own: each is a lemma about `SimulPair` instantiated at `second`
and flattened onto the physical registers by `compHom`. They are stated because the typing is the
point --- each of Bob's objects is an operator of the second player of the physical model, where
Alice's is one of the first. -/

section Bob

/-- **Bob's exact Pauli measurement at an arbitrary probe**, on his physical registers
`(B'', (Eb, B'))`. -/
def bobMTilde (W : Bas) (v : Anc F m) (a : F) :
    Matrix (PhysReg (Anc F m) F m d Mi.K) (PhysReg (Anc F m) F m d Mi.K) ℬ :=
  compHom (Mi.second.mTildeAnc W v a)

/-- It is projective, by the lemma that says Alice's is. -/
theorem isPVM_bobMTilde (W : Bas) (v : Anc F m) : IsPVMIn (Mi.bobMTilde W v) :=
  (Mi.second.isPVM_mTildeAnc W v).pushforward compHom_one

/-- **Bob's swap unitary** `V_B`, on the same registers. -/
def bobSwap : Matrix (PhysReg (Anc F m) F m d Mi.K) (PhysReg (Anc F m) F m d Mi.K) ℬ :=
  compHom Mi.second.swapA

theorem bobSwap_mul_conjTranspose : Mi.bobSwap * star Mi.bobSwap = 1 := by
  rw [bobSwap, ← map_star, ← map_mul, Mi.second.swapA_mul_conjTranspose, compHom_one]

theorem bobSwap_conjTranspose_mul : star Mi.bobSwap * Mi.bobSwap = 1 := by
  rw [bobSwap, ← map_star, ← map_mul, Mi.second.swapA_conjTranspose_mul, compHom_one]

/-- **Display `eq:qld-unitary-6` for Bob**: his swap unitary strips the pair measurement off his
exact Pauli measurement, leaving the Weyl syndrome on `B''` alone. The paper says "an entirely
analogous calculation shows"; here it is the same calculation, at the other instance. -/
theorem bobSwap_conj_bobMTilde (W : Bas) (v : Anc F m) (a : F) :
    Mi.bobSwap * Mi.bobMTilde W v a * star Mi.bobSwap
      = compHom (smulKron 1 (syn (weylOf W) v a)) := by
  rw [bobSwap, bobMTilde, ← map_star, ← map_mul, ← map_mul, Mi.second.swapU_conj_mTildeAnc]

/-- **Alice's exact Pauli measurement at an arbitrary probe**, on her physical registers
`(A'', (Ea, A'))` --- named here only so that the two sit side by side. -/
def aliceMTilde (W : Bas) (v : Anc F m) (a : F) :
    Matrix (PhysReg (Anc F m) F m d Mi.K) (PhysReg (Anc F m) F m d Mi.K) 𝒜 :=
  compHom (Mi.first.mTildeAnc W v a)

/-- It is projective. -/
theorem isPVM_aliceMTilde (W : Bas) (v : Anc F m) : IsPVMIn (Mi.aliceMTilde W v) :=
  (Mi.first.isPVM_mTildeAnc W v).pushforward compHom_one

/-- At the mirror, Alice's exact Pauli measurement is Bob's. -/
@[simp] theorem mirror_aliceMTilde : Mi.mirror.aliceMTilde = Mi.bobMTilde := rfl

/-- At the mirror, Bob's exact Pauli measurement is Alice's. -/
@[simp] theorem mirror_bobMTilde : Mi.mirror.bobMTilde = Mi.aliceMTilde := rfl

/-- **The two exact Pauli measurements lie on opposite sides of the physical cut.** The content is
the typing: this expression is well formed, and no expression comparing two objects built inside a
single `SimulPair` is. It is the left-hand side of `lem:qld-pauli-selfcons`. -/
def selfConsGap (W : Bas) (v : Anc F m) (a : F) : ℝ :=
  (phys (Anc F m) F m d M Mi.K).xSqNorm (Mi.aliceMTilde W v a) (Mi.bobMTilde W v a)

/-- **The gap is the same at the mirror**: the mirror's physical model is the physical model with
the players exchanged (`blockSwapIso`), and its two measurements are Bob's and Alice's. -/
theorem mirror_selfConsGap (W : Bas) (v : Anc F m) (a : F) :
    Mi.mirror.selfConsGap W v a = Mi.selfConsGap W v a :=
  phys_swap_xSqNorm (Mi.bobMTilde W v a) (Mi.aliceMTilde W v a)

end Bob

end MirrorSimul

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PauliArithmeticPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Exact arithmetic programs for the Pauli decision rules

These bridges identify the uniform field programs with the existing game
predicates. In particular the line test retains geometric membership, the
full-answer test evaluates at arbitrary field points, and the commutation
bit uses the entire tuple of the endpoint prescribed by the rule.
-/

noncomputable section
namespace MIPRE.QLD.PauliArithmeticProgram
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear
  Introspection.FieldLineCheck Introspection.FieldTableProgram
  Introspection.FieldGammaProgram

theorem parameter_eq_lineParam {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (origin direction point : Fin m → F) :
    parameter origin direction point = LIDT.CL.lineParam origin direction point :=
  parameter_eq origin direction point

/-- The executable coefficient/membership check is exactly the Pauli line rule. -/
theorem lineCheckProg_eq_lowDeg (k : ℕ) (hk : 1 ≤ k) {m n : ℕ}
    (origin direction point : Fin m → (shoupBinField k hk).carrier)
    (f : LIDT.LinePoly (shoupBinField k hk).carrier n)
    (a : (shoupBinField k hk).carrier) :
    lineCheckProg ((unary k, (shoupBinField k hk).vecBits origin,
      (shoupBinField k hk).vecBits direction, (shoupBinField k hk).vecBits point),
      (shoupBinField k hk).vecBits f, (shoupBinField k hk).toBits a) =
      lowDeg origin direction point f a := by
  apply Bool.eq_iff_iff.mpr
  rw [lineCheckProg_correct]
  simp only [lowDeg, LIDT.CL.lineVsPoint, decide_eq_true_eq,
    LIDT.LinePoly.eval, parameter_eq_lineParam]
  simp

/-- Canonical full Pauli rows follow the repository's binary cube order. -/
def answerRows {k m : ℕ} (E : BinField k) (h : (Fin m → Bool) → E.carrier) : List BitStr :=
  E.vecBits (fun i : Fin (2 ^ m) => h ((cubeEnumeration m).symm i))

/-- Width, queried point, full answer rows, and claimed point value. -/
def fullAnswerCheckProg : PolyTimeFun
    ((Unary × List BitStr × List BitStr) × BitStr) Bool :=
  ArrayProg.eqBits.comp ((tableProg.comp fst).pair snd)

theorem fullAnswerCheckProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (point : Fin m → (shoupBinField k hk).carrier)
    (h : (Fin m → Bool) → (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    fullAnswerCheckProg ((unary k, (shoupBinField k hk).vecBits point,
      answerRows (shoupBinField k hk) h), (shoupBinField k hk).toBits a) =
      decide (MvPolynomial.eval point (LowDegree.ldEnc h) = a) := by
  have hi : Function.Injective (shoupBinField k hk).toBits := by
    intro x y he
    simpa only [(shoupBinField k hk).ofBits_toBits] using
      congrArg (shoupBinField k hk).ofBits he
  simp only [fullAnswerCheckProg, comp_apply, pair_apply, fst_apply, snd_apply,
    answerRows, BinField.vecBits, List.map_ofFn, Function.comp_def,
    tableProg_correct, ArrayProg.eqBits_apply, hi.eq_iff]

/-- The trace probe used by rules five and seven. -/
theorem probeProg_eq_prb (k : ℕ) (hk : 1 ≤ k)
    (a r : (shoupBinField k hk).carrier) :
    probeProg (unary k, (shoupBinField k hk).toBits a, (shoupBinField k hk).toBits r) =
      bit (prb a r) := probeProg_correct k hk a r

/-- The trace commutation bit used by rules four through seven. -/
theorem gammaProg_eq_gam (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (ω : Omega (shoupBinField k hk).carrier m) :
    gammaProg (unary k,
      List.ofFn (fun i => ((shoupBinField k hk).toBits (ω.uX i),
        (shoupBinField k hk).toBits (ω.uZ i))),
      (shoupBinField k hk).toBits ω.rX, (shoupBinField k hk).toBits ω.rZ) =
      bit (gam ω) := gammaProg_correct k hk ω.uX ω.uZ ω.rX ω.rZ

end MIPRE.QLD.PauliArithmeticProgram
end

end

/- MIPRE.Background.QLD.Dummy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Removing the dummy coordinates (`lem:qld-global-dummy`)

The global polynomial measurements of `lem:qld-global-pvm` have outcomes in
`LowIndDegPoly F (4m) d`, polynomials in the `4m` coordinates of the padded point, while the
padded point measurements read only the `2m + 2` coordinates `xBlk`, `zBlk`, `alph`, `bet`
(`padPt_mats`). The remaining `2m - 2` coordinates are the paper's dummy coordinates `w`. This file
proves that an outcome which reads a dummy coordinate carries little state weight: if the
evaluated global measurement is `δ`-consistent, on average over a uniform point, with a point
measurement that does not read the dummy coordinates, then the total weight of such outcomes is at
most `2δ / (1 - 8md/q)`, hence `4δ` once `16 m d ≤ q`.

## The argument

Resample the dummy coordinates: for two independent uniform points `u`, `u'`, let `mix u u'` be
`u` with its dummy coordinates replaced by those of `u'`. The point measurement is the same at `u`
and at `mix u u'`, and `(u, u') ↦ (mix u u', mix u' u)` is an involution of the pairs, so the
consistency estimate holds at both points simultaneously. Adding the two, the operator
`P_u(g(u)) + P_u(g(mix u u'))` is at most `2 · 1` when the two values agree and at most `1` when
they differ (two distinct elements of a POVM sum to at most the identity; no projectivity is
used), which gives `∑_g ⟨G_g⟩ · Pr[g(u) = g(mix u u')] ≥ 1 - 2δ` (`sum_mass_mixAgree_ge`). For an
outcome that reads a dummy coordinate, `g(u) - g(mix u u')` is a nonzero polynomial in the `8m`
coordinates of the pair, of individual degree at most `d`, so Schwartz--Zippel bounds the
probability by `8md/q` (`card_mixAgree_le`); for one that does not, the probability is `1`
(`eval_mix_of_wIndep`). The two bounds give `sum_bad_mass_le`.

## The bridge to `MvPolynomial`

`LowIndDegPoly.toMv`, `degreeOf_rename_le` and `prob_agreeOn_le_individualDegree` (Schwartz--Zippel
for any finite variable type, which is what the pair `Fin (4m) ⊕ Fin (4m)` needs) were written
here and now live in `MIPRE/Background/LIDT/Coefficients.lean`, where the simultaneous low-degree
test can use them too.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The state is that of a
bipartite model `K` --- the model in which the low individual degree test is applied, `padModel`,
or any other --- the global measurement is a POVM `G` in the first player's algebra (`POVMIn`),
evaluated at a point by `evalPOVMIn`, the point measurement is a family of POVMs in the second
player's algebra, and the weight of an outcome is the Born probability `K.bornProb (G.op g) 1`.
That two distinct elements of a POVM sum to at most one holds in any star-ordered ring
(`POVMIn.add_le_one`), and the elements of `G` are nonnegative as those of a POVM, so neither
measurement needs to be projective. The second player's version is the first player's in the
exchanged model `K.swap` (`BipartiteModel.inconsistency_swap`, `BipartiteModel.bornProb_swap`).
The polynomial half is unchanged.
-/

noncomputable section

namespace MIPRE

open Finset

/-! ## Born-rule and POVM facts -/

section Born

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- The Born probability is additive in the second player's operator. -/
theorem bornProb_add_right (M : BipartiteModel 𝒞 𝒜 ℬ) (X : 𝒜) (Y Z : ℬ) :
    M.bornProb X (Y + Z) = M.bornProb X Y + M.bornProb X Z := by
  have h := M.bornProb_sub_right X (Y + Z) Z
  rw [add_sub_cancel_right] at h
  linarith

end Born

/-- **Two distinct elements of a POVM sum to at most one**, in any star-ordered ring. -/
theorem POVMIn.add_le_one {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    {A : Type*} [Fintype A] [DecidableEq A] (M : POVMIn A R) {b b' : A} (h : b ≠ b') :
    M.op b + M.op b' ≤ 1 := by
  have hpair : M.op b + M.op b' = ∑ x ∈ ({b, b'} : Finset A), M.op x :=
    (Finset.sum_pair (f := fun x => M.op x) h).symm
  rw [← M.sum_op, hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun a _ _ => M.op_nonneg a

theorem sum_ite_eq_zero_sub {α β : Type*} [Fintype α] [DecidableEq α] [AddCommGroup β] (a : α)
    (x : α → β) : (∑ b, if a = b then 0 else x b) = (∑ b, x b) - x a := by
  have h : ((∑ b, if a = b then 0 else x b) + ∑ b, if a = b then x b else 0) = ∑ b, x b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_ite_eq univ a x, if_pos (mem_univ a)] at h
  exact eq_sub_of_add_eq h

end MIPRE

namespace MIPRE.QLD

open Finset MIPRE MIPRE.LIDT MvPolynomial

/-! ## The inconsistency of an evaluated global measurement, unfolded -/

section Mass

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

/-- **A global measurement evaluated at a point**: the POVM with outcomes in `F` whose element at
`a` is the sum of the elements at the polynomials `g` with `g(u) = a`. The model form of
`LIDT.evalPOVM`, in any star-ordered ring. -/
def evalPOVMIn {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (G : POVMIn (LowIndDegPoly (F := F) (m := n) (d := d)) R) (u : Point F n) : POVMIn F R :=
  G.map fun g => g.eval u

theorem evalPOVMIn_op {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (G : POVMIn (LowIndDegPoly (F := F) (m := n) (d := d)) R) (u : Point F n) (a : F) :
    (evalPOVMIn G u).op a = ∑ g ∈ univ.filter fun g => g.eval u = a, G.op g :=
  POVMIn.map_op _ _ _

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [PartialOrder ℬ]

/-- **The inconsistency of an evaluated global measurement with a point measurement** is one minus
the average weight the global outcome's value at the point receives from the point measurement:
`1 - ∑_u μ_u ∑_g ⟨G_g ⊗ P_u(g(u))⟩`. -/
theorem inconsistency_evalPOVM_eq [StarOrderedRing 𝒜] (μ : Point F n → ℝ) (hμ : ∑ u, μ u = 1)
    {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := n) (d := d)) 𝒜) (P : Point F n → POVMIn F ℬ) :
    K.inconsistency μ (evalPOVMIn G) P
      = 1 - ∑ u, μ u * ∑ g, K.bornProb (G.op g) ((P u).op (g.eval u)) := by
  have hfib : ∀ u, (∑ a : F, ∑ b : F, if a = b then 0 else
      K.bornProb ((evalPOVMIn G u).op a) ((P u).op b))
      = ∑ g, ∑ b : F, if g.eval u = b then 0 else K.bornProb (G.op g) ((P u).op b) := by
    intro u
    have h1 : ∀ a b : F, (if a = b then (0 : ℝ) else
        K.bornProb ((evalPOVMIn G u).op a) ((P u).op b))
        = ∑ g ∈ univ.filter fun g : LowIndDegPoly (F := F) (m := n) (d := d) => g.eval u = a,
            if a = b then 0 else K.bornProb (G.op g) ((P u).op b) := by
      intro a b
      rw [evalPOVMIn_op, K.bornProb_sum_left]
      split_ifs
      · simp
      · rfl
    simp_rw [h1]
    rw [← Finset.sum_fiberwise univ fun g : LowIndDegPoly (F := F) (m := n) (d := d) => g.eval u]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [(mem_filter.mp hg).2]
  have hsum : ∀ u, (∑ g, ∑ b : F, if g.eval u = b then 0 else
      K.bornProb (G.op g) ((P u).op b))
      = 1 - ∑ g, K.bornProb (G.op g) ((P u).op (g.eval u)) := by
    intro u
    simp_rw [sum_ite_eq_zero_sub, ← K.bornProb_sum_right, (P u).sum_op]
    rw [Finset.sum_sub_distrib, ← K.bornProb_sum_left, G.sum_op, K.bornProb_one_one hK]
  unfold BipartiteModel.inconsistency
  simp only [hfib, hsum, mul_sub, mul_one, Finset.sum_sub_distrib, hμ]

omit [PartialOrder ℬ] in
/-- The total weight of a POVM's outcomes is one. -/
theorem sum_bornProb_M_one {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1) {A : Type*} [Fintype A]
    (G : POVMIn A 𝒜) : ∑ g, K.bornProb (G.op g) 1 = 1 := by
  rw [← K.bornProb_sum_left, G.sum_op, K.bornProb_one_one hK]

end Mass

/-! ## The dummy coordinates -/

section Dummy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- A coordinate of the padded point that no padded point measurement reads: everything past
`xBlk`, `zBlk`, `alph`, `bet`. -/
def IsDummy (i : Fin (4 * m)) : Prop := 2 * m + 2 ≤ (i : ℕ)

instance : DecidablePred (IsDummy (m := m)) := fun i =>
  inferInstanceAs (Decidable (2 * m + 2 ≤ (i : ℕ)))

theorem not_isDummy_xIdx (i : Fin m) : ¬ IsDummy (xIdx m i) := by
  simp only [IsDummy, xIdx_val, not_le]
  have := i.isLt
  omega

theorem not_isDummy_zIdx (i : Fin m) : ¬ IsDummy (zIdx m i) := by
  simp only [IsDummy, zIdx_val, not_le]
  have := i.isLt
  omega

theorem not_isDummy_aIdx : ¬ IsDummy (aIdx m) := by
  simp only [IsDummy, aIdx_val, not_le]
  omega

theorem not_isDummy_bIdx : ¬ IsDummy (bIdx m) := by
  simp only [IsDummy, bIdx_val, not_le]
  omega

omit [NeZero m] in
/-- For `m = 1` there are no dummy coordinates. -/
theorem not_isDummy_of_eq_one (hm : m = 1) (i : Fin (4 * m)) : ¬ IsDummy i := by
  simp only [IsDummy, not_le]
  have := i.isLt
  omega

/-- **Resampling the dummy coordinates**: `u` with its dummy coordinates replaced by those of
`u'`. -/
def mix (u u' : Point F (4 * m)) : Point F (4 * m) := fun i => if IsDummy i then u' i else u i

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem mix_apply_of_not (u u' : Point F (4 * m)) {i : Fin (4 * m)} (h : ¬ IsDummy i) :
    mix u u' i = u i := if_neg h

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem mix_apply_of (u u' : Point F (4 * m)) {i : Fin (4 * m)} (h : IsDummy i) :
    mix u u' i = u' i := if_pos h

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
@[simp] theorem xBlk_mix (u u' : Point F (4 * m)) : xBlk (mix u u') = xBlk u :=
  funext fun i => mix_apply_of_not u u' (not_isDummy_xIdx i)

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
@[simp] theorem zBlk_mix (u u' : Point F (4 * m)) : zBlk (mix u u') = zBlk u :=
  funext fun i => mix_apply_of_not u u' (not_isDummy_zIdx i)

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
@[simp] theorem alph_mix (u u' : Point F (4 * m)) : alph (mix u u') = alph u :=
  mix_apply_of_not u u' not_isDummy_aIdx

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
@[simp] theorem bet_mix (u u' : Point F (4 * m)) : bet (mix u u') = bet u :=
  mix_apply_of_not u u' not_isDummy_bIdx

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem mix_mix (u u' : Point F (4 * m)) : mix (mix u u') (mix u' u) = u := by
  funext i
  unfold mix
  split_ifs <;> rfl

/-- The involution of pairs of points that exchanges their dummy coordinates. -/
def mixSwap : Point F (4 * m) × Point F (4 * m) ≃ Point F (4 * m) × Point F (4 * m) where
  toFun p := (mix p.1 p.2, mix p.2 p.1)
  invFun p := (mix p.1 p.2, mix p.2 p.1)
  left_inv p := Prod.ext (mix_mix p.1 p.2) (mix_mix p.2 p.1)
  right_inv p := Prod.ext (mix_mix p.1 p.2) (mix_mix p.2 p.1)

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
@[simp] theorem mixSwap_apply_fst (p : Point F (4 * m) × Point F (4 * m)) :
    (mixSwap p).1 = mix p.1 p.2 := rfl

/-- **The padded point measurement does not read the dummy coordinates.** -/
theorem padPt_mix {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    [PartialOrder R] [StarOrderedRing R] [StarProper R]
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u u' : Point F (4 * m)) : padPt hS (mix u u') = padPt hS u :=
  POVMIn.ext' fun a => by rw [padPt_mats, padPt_mats, xBlk_mix, zBlk_mix, alph_mix, bet_mix]

/-- **`w`-independence**: a coefficient vector with no monomial involving a dummy coordinate. -/
def WIndep (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) : Prop :=
  ∀ e : Fin (4 * m) → Fin (d + 1), (∃ i, IsDummy i ∧ e i ≠ 0) → g e = 0

instance : DecidablePred (WIndep (F := F) (m := m) (d := d)) := fun g =>
  inferInstanceAs (Decidable (∀ e : Fin (4 * m) → Fin (d + 1),
    (∃ i, IsDummy i ∧ e i ≠ 0) → g e = 0))

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem wIndep_of_eq_one (hm : m = 1) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    WIndep g := fun _ ⟨i, hi, _⟩ => absurd hi (not_isDummy_of_eq_one hm i)

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- A `w`-independent outcome takes the same value after resampling the dummy coordinates. -/
theorem eval_mix_of_wIndep {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : WIndep g)
    (u u' : Point F (4 * m)) : g.eval (mix u u') = g.eval u := by
  unfold LowIndDegPoly.eval
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : ∃ i, IsDummy i ∧ e i ≠ 0
  · rw [hg e he, zero_mul, zero_mul]
  · push Not at he
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : IsDummy i
    · rw [he i hi]
      simp
    · rw [mix_apply_of_not u u' hi]

/-! ### Schwartz--Zippel on the pair -/

/-- The substitution that reads the dummy coordinates from the second point of a pair. -/
def dumSub (i : Fin (4 * m)) : Fin (4 * m) ⊕ Fin (4 * m) :=
  if IsDummy i then Sum.inr i else Sum.inl i

omit [NeZero m] in
theorem dumSub_injective : Function.Injective (dumSub (m := m)) := by
  intro i j h
  unfold dumSub at h
  split_ifs at h <;> simp_all

omit [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
theorem comp_dumSub (x : Fin (4 * m) ⊕ Fin (4 * m) → F) :
    x ∘ dumSub = mix (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext i
  simp only [Function.comp_apply, dumSub, mix]
  split_ifs <;> rfl

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- An outcome that reads a dummy coordinate is a different polynomial of the pair before and
after the resampling. -/
theorem rename_toMv_ne {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : ¬ WIndep g) :
    rename Sum.inl g.toMv ≠ rename dumSub g.toMv := by
  intro heq
  unfold WIndep at hg
  push Not at hg
  obtain ⟨e, ⟨i, hi, hei⟩, hge⟩ := hg
  set inl : Fin (4 * m) → Fin (4 * m) ⊕ Fin (4 * m) := Sum.inl with hinl
  have hinj : Function.Injective inl := Sum.inl_injective
  have h1 : (rename inl g.toMv).coeff (Finsupp.mapDomain inl (expFinsupp e)) = g e := by
    rw [coeff_rename_mapDomain _ hinj, LowIndDegPoly.coeff_toMv]
  have h2 : (rename dumSub g.toMv).coeff (Finsupp.mapDomain inl (expFinsupp e)) = 0 := by
    refine coeff_rename_eq_zero _ _ _ fun v hv => ?_
    exfalso
    have hval := congrArg (fun w : Fin (4 * m) ⊕ Fin (4 * m) →₀ ℕ => w (inl i)) hv
    have hnot : inl i ∉ Set.range (dumSub (m := m)) := by
      rintro ⟨j, hj⟩
      unfold dumSub at hj
      by_cases hD : IsDummy j
      · rw [if_pos hD, hinl] at hj
        exact absurd hj (by simp)
      · rw [if_neg hD, hinl, Sum.inl.injEq] at hj
        subst hj
        exact hD hi
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, Finsupp.mapDomain_apply hinj,
      expFinsupp_apply] at hval
    exact hei (Fin.ext (by simpa using hval.symm))
  rw [heq, h2] at h1
  exact hge h1.symm

/-- The pairs of points at which an outcome takes the same value before and after resampling
the dummy coordinates. -/
def mixAgree (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    Finset (Point F (4 * m) × Point F (4 * m)) :=
  univ.filter fun p => g.eval p.1 = g.eval (mix p.1 p.2)

omit [Algebra (ZMod 2) F] [NeZero m] in
theorem mixAgree_eq_univ_of_wIndep {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : WIndep g) : mixAgree g = univ :=
  Finset.filter_true_of_mem fun p _ => (eval_mix_of_wIndep hg p.1 p.2).symm

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **Schwartz--Zippel for the dummy coordinates**: an outcome that reads a dummy coordinate
takes the same value before and after the resampling with probability at most `8md/q`. -/
theorem card_mixAgree_le {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : ¬ WIndep g) :
    ((mixAgree g).card : ℝ) / (Fintype.card F : ℝ) ^ (4 * m + 4 * m)
      ≤ ((4 * m + 4 * m : ℕ) : ℝ) * d / Fintype.card F := by
  have h := LowDegree.prob_agreeOn_le_individualDegree (rename_toMv_ne hg)
    (degreeOf_rename_le Sum.inl_injective (LowIndDegPoly.degreeOf_toMv_le g))
    (degreeOf_rename_le dumSub_injective (LowIndDegPoly.degreeOf_toMv_le g))
  have hcard : (LowDegree.agreeOn (rename Sum.inl g.toMv) (rename dumSub g.toMv)).card
      = (mixAgree g).card := by
    refine Finset.card_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun x => ?_
    rw [LowDegree.mem_agreeOn, mixAgree, mem_filter, eval_rename, eval_rename,
      LowIndDegPoly.eval_toMv, LowIndDegPoly.eval_toMv, comp_dumSub]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [hcard, Fintype.card_sum, Fintype.card_fin] at h
  exact h

/-! ### The weight of the outcomes that read a dummy coordinate -/

section Weight

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **The resampling estimate.** If the evaluated global measurement is `δ`-consistent, on average
over a uniform point, with a point measurement that does not read the dummy coordinates, then
`∑_g ⟨G_g⟩ · Pr[g(u) = g(mix u u')] ≥ 1 - 2δ`: the consistency holds at `u` and at `mix u u'`
simultaneously, and two distinct elements of a POVM sum to at most one. -/
theorem sum_mass_mixAgree_ge {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜)
    (P : Point F (4 * m) → POVMIn F ℬ) (hP : ∀ u u', P (mix u u') = P u) {δ : ℝ}
    (hcons : K.inconsistency (uniform (Point F (4 * m))) (evalPOVMIn G) P ≤ δ) :
    1 - 2 * δ ≤ ∑ g, K.bornProb (G.op g) 1
      * (((mixAgree g).card : ℝ) / (Fintype.card F : ℝ) ^ (4 * m + 4 * m)) := by
  set μ := uniform (Point F (4 * m)) with hμdef
  have hμ1 : ∑ u, μ u = 1 := sum_uniform_eq_one _
  set c : ℝ := (Fintype.card (Point F (4 * m)) : ℝ)⁻¹ with hc
  have hcard_c : (Fintype.card (Point F (4 * m)) : ℝ) * c = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  set S : Point F (4 * m) → ℝ :=
    fun u => ∑ g, K.bornProb (G.op g) ((P u).op (g.eval u)) with hS
  have h1 : 1 - δ ≤ ∑ u, c * S u := by
    rw [inconsistency_evalPOVM_eq μ hμ1 hK G P] at hcons
    have : ∑ u, μ u * ∑ g, K.bornProb (G.op g) ((P u).op (g.eval u)) = ∑ u, c * S u := rfl
    linarith
  have hpair : ∑ p : Point F (4 * m) × Point F (4 * m), c * c * S p.1 = ∑ u, c * S u := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc (Fintype.card (Point F (4 * m)) : ℝ) * (c * c * S u)
        = ((Fintype.card (Point F (4 * m)) : ℝ) * c) * (c * S u) := by ring
      _ = c * S u := by rw [hcard_c, one_mul]
  have hswap : ∑ p : Point F (4 * m) × Point F (4 * m), c * c * S (mix p.1 p.2)
      = ∑ p : Point F (4 * m) × Point F (4 * m), c * c * S p.1 := by
    have := Equiv.sum_comp mixSwap (fun p : Point F (4 * m) × Point F (4 * m) => c * c * S p.1)
    simpa only [mixSwap_apply_fst] using this
  have h2 : 2 * (1 - δ)
      ≤ ∑ p : Point F (4 * m) × Point F (4 * m), c * c * (S p.1 + S (mix p.1 p.2)) := by
    have e1 : 1 - δ ≤ ∑ p : Point F (4 * m) × Point F (4 * m), c * c * S p.1 := by
      rw [hpair]; exact h1
    have e2 : 1 - δ ≤ ∑ p : Point F (4 * m) × Point F (4 * m), c * c * S (mix p.1 p.2) := by
      rw [hswap]; exact e1
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have hpt : ∀ (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) (u u' : Point F (4 * m)),
      K.bornProb (G.op g) ((P u).op (g.eval u))
        + K.bornProb (G.op g) ((P (mix u u')).op (g.eval (mix u u')))
        ≤ (1 + if g.eval u = g.eval (mix u u') then 1 else 0) * K.bornProb (G.op g) 1 := by
    intro g u u'
    have hG := G.op_nonneg g
    rw [hP, ← bornProb_add_right]
    split_ifs with heq
    · rw [heq]
      calc K.bornProb (G.op g)
            ((P u).op (g.eval (mix u u')) + (P u).op (g.eval (mix u u')))
          ≤ K.bornProb (G.op g) (1 + 1) :=
            bornProb_mono_right K hG (add_le_add ((P u).op_le_one _) ((P u).op_le_one _))
        _ = (1 + 1) * K.bornProb (G.op g) 1 := by rw [bornProb_add_right]; ring
    · calc K.bornProb (G.op g) ((P u).op (g.eval u) + (P u).op (g.eval (mix u u')))
          ≤ K.bornProb (G.op g) 1 := bornProb_mono_right K hG ((P u).add_le_one heq)
        _ = (1 + 0) * K.bornProb (G.op g) 1 := by ring
  have hc2 : ∑ _p : Point F (4 * m) × Point F (4 * m), c * c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    calc ((Fintype.card (Point F (4 * m)) : ℝ) * Fintype.card (Point F (4 * m))) * (c * c)
        = ((Fintype.card (Point F (4 * m)) : ℝ) * c) * (Fintype.card (Point F (4 * m)) * c) := by
          ring
      _ = 1 := by rw [hcard_c, one_mul]
  have hsum : ∑ p : Point F (4 * m) × Point F (4 * m), c * c * (S p.1 + S (mix p.1 p.2))
      ≤ ∑ g, K.bornProb (G.op g) 1 * (1 + ((mixAgree g).card : ℝ) * (c * c)) := by
    calc ∑ p : Point F (4 * m) × Point F (4 * m), c * c * (S p.1 + S (mix p.1 p.2))
        = ∑ p : Point F (4 * m) × Point F (4 * m), ∑ g, c * c
            * (K.bornProb (G.op g) ((P p.1).op (g.eval p.1))
              + K.bornProb (G.op g) ((P (mix p.1 p.2)).op (g.eval (mix p.1 p.2)))) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          show c * c * (∑ g, K.bornProb (G.op g) ((P p.1).op (g.eval p.1))
            + ∑ g, K.bornProb (G.op g) ((P (mix p.1 p.2)).op (g.eval (mix p.1 p.2)))) = _
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ p : Point F (4 * m) × Point F (4 * m), ∑ g, c * c
            * ((1 + if g.eval p.1 = g.eval (mix p.1 p.2) then 1 else 0)
              * K.bornProb (G.op g) 1) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun g _ => ?_
          exact mul_le_mul_of_nonneg_left (hpt g p.1 p.2) (by positivity)
      _ = ∑ g, K.bornProb (G.op g) 1 * (1 + ((mixAgree g).card : ℝ) * (c * c)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          have hind : ∑ p : Point F (4 * m) × Point F (4 * m),
              c * c * (if g.eval p.1 = g.eval (mix p.1 p.2) then (1 : ℝ) else 0)
              = c * c * (mixAgree g).card := by
            rw [← Finset.mul_sum, Finset.sum_boole, mixAgree]
          calc ∑ p : Point F (4 * m) × Point F (4 * m), c * c
                * ((1 + if g.eval p.1 = g.eval (mix p.1 p.2) then (1 : ℝ) else 0)
                  * K.bornProb (G.op g) 1)
              = K.bornProb (G.op g) 1 * ((∑ _p : Point F (4 * m) × Point F (4 * m), c * c)
                + ∑ p : Point F (4 * m) × Point F (4 * m),
                    c * c * (if g.eval p.1 = g.eval (mix p.1 p.2) then (1 : ℝ) else 0)) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun p _ => ?_
                ring
            _ = K.bornProb (G.op g) 1 * (1 + ((mixAgree g).card : ℝ) * (c * c)) := by
                rw [hc2, hind]
                ring
  have hmass : ∑ g, K.bornProb (G.op g) 1 = 1 := sum_bornProb_M_one hK G
  have hcc : c * c = ((Fintype.card F : ℝ) ^ (4 * m + 4 * m))⁻¹ := by
    rw [hc, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_inv, ← pow_add]
  have hfin : ∑ g, K.bornProb (G.op g) 1 * (1 + ((mixAgree g).card : ℝ) * (c * c))
      = 1 + ∑ g, K.bornProb (G.op g) 1
          * (((mixAgree g).card : ℝ) / (Fintype.card F : ℝ) ^ (4 * m + 4 * m)) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hmass, hcc, div_eq_mul_inv]
  linarith

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **`lem:qld-global-dummy`.** If the evaluated global measurement is `δ`-consistent with a point
measurement that does not read the dummy coordinates, the total weight of the outcomes that read
one satisfies `(1 - 8md/q) · weight ≤ 2δ`. -/
theorem sum_bad_mass_le {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜)
    (P : Point F (4 * m) → POVMIn F ℬ) (hP : ∀ u u', P (mix u u') = P u) {δ : ℝ}
    (hcons : K.inconsistency (uniform (Point F (4 * m))) (evalPOVMIn G) P ≤ δ) :
    (1 - ((4 * m + 4 * m : ℕ) : ℝ) * d / Fintype.card F)
      * ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb (G.op g) 1 ≤ 2 * δ := by
  have h := sum_mass_mixAgree_ge hK G P hP hcons
  have hmass := sum_bornProb_M_one hK G
  set η : ℝ := ((4 * m + 4 * m : ℕ) : ℝ) * d / Fintype.card F with hη
  set Q : ℝ := (Fintype.card F : ℝ) ^ (4 * m + 4 * m) with hQ
  have hQpos : 0 < Q := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hPQ : (Fintype.card (Point F (4 * m) × Point F (4 * m)) : ℝ) = Q := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [hQ, pow_add]
  rw [← Finset.sum_filter_add_sum_filter_not univ fun g => WIndep g] at h hmass
  have hgood : ∑ g ∈ univ.filter (fun g => WIndep g),
      K.bornProb (G.op g) 1 * (((mixAgree g).card : ℝ) / Q)
      = ∑ g ∈ univ.filter (fun g => WIndep g), K.bornProb (G.op g) 1 := by
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [mixAgree_eq_univ_of_wIndep (mem_filter.mp hg).2, Finset.card_univ, hPQ,
      div_self hQpos.ne', mul_one]
  have hbad : ∑ g ∈ univ.filter (fun g => ¬ WIndep g),
      K.bornProb (G.op g) 1 * (((mixAgree g).card : ℝ) / Q)
      ≤ η * ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb (G.op g) 1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (card_mixAgree_le (mem_filter.mp hg).2)
      (K.bornProb_nonneg (G.op_nonneg g) zero_le_one)
  rw [hgood] at h
  rw [sub_mul, one_mul]
  linarith

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- `lem:qld-global-dummy` with the standing assumption `16 m d ≤ q`: the weight of the outcomes
that read a dummy coordinate is at most `4δ`. -/
theorem sum_bad_mass_le_of_le {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜)
    (P : Point F (4 * m) → POVMIn F ℬ) (hP : ∀ u u', P (mix u u') = P u) {δ : ℝ}
    (hcons : K.inconsistency (uniform (Point F (4 * m))) (evalPOVMIn G) P ≤ δ)
    (hq : 16 * m * d ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb (G.op g) 1 ≤ 4 * δ := by
  have h := sum_bad_mass_le hK G P hP hcons
  have hB : 0 ≤ ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb (G.op g) 1 :=
    Finset.sum_nonneg fun g _ => K.bornProb_nonneg (G.op_nonneg g) zero_le_one
  have hη : ((4 * m + 4 * m : ℕ) : ℝ) * d / Fintype.card F ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have : ((16 * m * d : ℕ) : ℝ) ≤ Fintype.card F := Nat.cast_le.mpr hq
    push_cast at this ⊢
    linarith
  nlinarith

end Weight

end Dummy

end MIPRE.QLD

end

end


