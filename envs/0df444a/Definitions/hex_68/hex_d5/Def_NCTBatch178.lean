-- Prove2me | Definitions.hex_68.hex_d5.Def_NCTBatch178
-- name    : NCTBatch178
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:38:38.439383+00:00
-- url     : https://prove2.me/theorems/68d5cda9-691e-534e-bdd7-ced0e03a6880
-- title:
--   Marginals of extracted point measurements
-- statement:
--   The marginals of the combined measurement approximate the original point measurements. Transport through the padded ancillary register lets the same estimates apply in the extended game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/MTilde.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.Helper, MIPRE.Background.QLD.AncTransport, MIPRE.Background.QLD.Multilinear.

import Definitions.hex_97.hex_c7.Def_NCTBatch166
import Definitions.hex_d2.hex_aa.Def_NCTBatch138
import Definitions.hex_84.hex_2a.Def_NCTBatch041
import Definitions.hex_ed.hex_dc.Def_NCTBatch105

/- MIPRE.Background.QLD.Helper -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The marginals track the point measurements (`lem:qld-helper`)

Stage 5 uses the simultaneous pair measurement of `lem:qld-simultaneous` through two statements,
the paper's `lem:qld-constructing-the-paulis-helper`. For `W ∈ {X, Z}`, on average over a uniform
point `u ∈ F_q^m`, with `S^W_a` the evaluated `W` marginal of Alice's pair measurement and
`M̂^{W,u}_a` the expanded point measurement:

* **cross-party**: `∑_a ⟨S^W_a ⊗ M̂^{B,W,u}_a⟩ ≥ 1 - δ_S`, the consistency read as an agreement;
* **same-party**: `∑_a ‖(S^W_a (1 - M̂^{A,W,u}_a) ⊗ 1) Φ‖² ≤ 4 δ_S + 2 κ`, in which *both*
  factors sit on Alice --- the form the Pauli construction needs, since it multiplies the
  marginal by the point measurement on one side.

`κ` is the self-consistency of the expanded point measurements (`lem:qld-expanded-points`,
`172 ε`), which is what lets the second statement cross from one party to the other.

## The identity behind the same-party statement

With `T = S^W_a` and `A = M̂^{A,W,u}_a` projectors on Alice, `B = M̂^{B,W,u}_a` a projector on
Bob, and `Φ` the state,

`T ⊗ 1 · (1 - A ⊗ 1) = (1 - 1 ⊗ B)(T ⊗ 1 - 1 ⊗ B) - (T ⊗ 1)(A ⊗ 1 - 1 ⊗ B)`,

because the cross terms `(T ⊗ 1)(1 ⊗ B)` cancel and `(1 - 1 ⊗ B)(1 ⊗ B) = 0` by projectivity of
`B`. Both factors in front are contractions, so the deviation of the same-party product is at most
the sum of the two cross-party deviations: the first is the consistency of the marginal with Bob's
point measurement, the second the self-consistency of the point measurements. No positivity of the
state is used beyond its being a unit vector.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The pair measurement is a
`SimulPair M S K ι δ` of a projective strategy `S` of a bipartite model `M`: its measurements live
in the model `K`, and the expanded point measurements, POVMs of the register model
`M.reg (Anc F m)`, are read in `K` through the embedding `ι`. The identity above is an identity in
`K`'s algebra, `T ⊗ 1` being `K.πA T` and `1 ⊗ B` being `K.πB B`; the expanded self-consistency
of `lem:qld-expanded-points` is carried to `K` exactly along `ι` (`SimulPair.xSqNorm_aOp`). The
projectivity of the strategy, a hypothesis of the matrix statements, is a field of `S`.
-/

noncomputable section

namespace MIPRE

open Finset

/-! ## The same-party deviation -/

section SameParty

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- **The key identity**: the same-party product `T (1 - A)` is a combination of the two
cross-party deviations, `T ⊗ 1 - 1 ⊗ B` and `A ⊗ 1 - 1 ⊗ B`. -/
theorem aOp_mul_one_sub_eq (M : BipartiteModel 𝒞 𝒜 ℬ) {T A : 𝒜} {B : ℬ} (hBi : B * B = B) :
    M.πA (T * (1 - A))
      = (1 - M.πB B) * (M.πA T - M.πB B) - M.πA T * (M.πA A - M.πB B) := by
  have hBB : M.πB B * M.πB B = M.πB B := by rw [← map_mul, hBi]
  have hcomm : M.πA T * M.πB B = M.πB B * M.πA T := (M.commute T B).eq
  rw [map_mul, map_sub, map_one]
  simp only [mul_sub, sub_mul, mul_one, one_mul, hBB, hcomm]
  abel

/-- **The same-party deviation is at most the two cross-party ones.** -/
theorem snorm_aOp_mul_one_sub_le (M : BipartiteModel 𝒞 𝒜 ℬ) {T A : 𝒜} {B : ℬ}
    (hT : star T = T) (hTi : T * T = T) (hB : star B = B) (hBi : B * B = B) :
    M.snorm (M.πA (T * (1 - A))) ≤ M.xNorm T B + M.xNorm A B := by
  have hbT : M.Bnd (M.πA T) 1 := M.bnd_πA_of_isStarProjection ⟨hTi, hT⟩
  have hbB : M.Bnd (1 - M.πB B) 1 := by
    have h := M.bnd_πB_of_isStarProjection (IsStarProjection.one_sub ⟨hBi, hB⟩)
    rwa [map_sub, map_one] at h
  rw [aOp_mul_one_sub_eq M hBi, BipartiteModel.xNorm, BipartiteModel.xNorm]
  refine le_trans (M.snorm_sub_le _ _) (add_le_add ?_ ?_)
  · have := M.snorm_mul_le hbB (M.πA T - M.πB B)
    rwa [one_mul] at this
  · have := M.snorm_mul_le hbT (M.πA A - M.πB B)
    rwa [one_mul] at this

/-- The squared form, at the usual cost of a factor two. -/
theorem snorm_sq_aOp_mul_one_sub_le (M : BipartiteModel 𝒞 𝒜 ℬ) {T A : 𝒜} {B : ℬ}
    (hT : star T = T) (hTi : T * T = T) (hB : star B = B) (hBi : B * B = B) :
    M.snorm (M.πA (T * (1 - A))) ^ 2 ≤ 2 * M.xSqNorm T B + 2 * M.xSqNorm A B := by
  have h := snorm_aOp_mul_one_sub_le M (A := A) hT hTi hB hBi
  have h0 := M.snorm_nonneg (M.πA (T * (1 - A)))
  rw [M.xSqNorm_eq_sq, M.xSqNorm_eq_sq]
  nlinarith [sq_nonneg (M.xNorm T B - M.xNorm A B), M.xNorm_nonneg T B, M.xNorm_nonneg A B]

end SameParty

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## One minus the inconsistency is the agreement -/

section Agreement

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-- **The inconsistency is one minus the agreement.** -/
theorem sum_bornProb_diag_eq {μ : X → ℝ} (hμ : ∑ x, μ x = 1) {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hM : ‖M.ψ‖ = 1) (P : X → POVMIn A 𝒜) (Q : X → POVMIn A ℬ) :
    ∑ x, μ x * ∑ a, M.bornProb ((P x).op a) ((Q x).op a) = 1 - M.inconsistency μ P Q := by
  have hx : ∀ x, ∑ a, M.bornProb ((P x).op a) ((Q x).op a)
      = 1 - pairInconsistency M (P x) (Q x) := fun x => sum_diag_eq_one_sub hM (P x) (Q x)
  rw [Finset.sum_congr rfl fun x (_ : x ∈ univ) => by rw [hx x],
    show M.inconsistency μ P Q = ∑ x, μ x * pairInconsistency M (P x) (Q x) from rfl,
    Finset.sum_congr rfl fun x (_ : x ∈ univ) => mul_sub (μ x) 1 (pairInconsistency M (P x) (Q x)),
    Finset.sum_sub_distrib]
  simp only [mul_one]
  rw [hμ]

end Agreement

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]

/-! ## The self-consistency of the expanded point measurements, at a uniform point -/

section SelfCons

omit [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ] in
/-- **The verifier's `W` block is uniform**: an average over contents of a function of the
content's `W` point is the average over a uniform point. -/
theorem sum_content_pt (W : Bas) (f : Point F m → ℝ) :
    ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * f (c.pt W)
      = ∑ u, uniform (Point F m) u * f u := by
  cases W with
  | X =>
      have h := sum_content_blocks (F := F) (m := m) (fun x _z => f x)
      rw [show (∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * f (c.pt .X))
          = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * (fun x (_z : Point F m) =>
            f x) c.uX c.uZ from rfl, h]
      refine Finset.sum_congr rfl fun x _ => ?_
      show (∑ _z : Point F m, uniform (Point F m) x * uniform (Point F m) _z * f x) = _
      rw [Finset.sum_congr rfl fun z (_ : z ∈ univ) =>
        show uniform (Point F m) x * uniform (Point F m) z * f x
          = uniform (Point F m) x * f x * uniform (Point F m) z from by ring,
        ← Finset.mul_sum, sum_uniform_eq_one, mul_one]
  | Z =>
      have h := sum_content_blocks (F := F) (m := m) (fun (_x : Point F m) z => f z)
      rw [show (∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * f (c.pt .Z))
          = ∑ c : Content F m, (Fintype.card (Content F m) : ℝ)⁻¹ * (fun (_x : Point F m) z =>
            f z) c.uX c.uZ from rfl, h, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      show (∑ _x : Point F m, uniform (Point F m) _x * uniform (Point F m) z * f z) = _
      rw [Finset.sum_congr rfl fun x (_ : x ∈ univ) =>
        show uniform (Point F m) x * uniform (Point F m) z * f z
          = uniform (Point F m) z * f z * uniform (Point F m) x from by ring,
        ← Finset.mul_sum, sum_uniform_eq_one, mul_one]

/-- `lem:qld-expanded-points`, read at a uniform point rather than at the verifier's content: the
content's `W` block is uniform, and the hatted measurement at a content is the one at its point. -/
theorem sum_uniform_xSqNorm_hatMats_le {M : BipartiteModel 𝒞 𝒜 ℬ} {hm : m ∣ Fintype.card F}
    {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
    {ε : ℝ} (hM : ‖M.ψ‖ = 1) (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (W : Bas) :
    ∑ u, uniform (Point F m) u * ∑ a : F,
        (M.reg (Anc F m)).xSqNorm (hatMats PA W u a) (hatMats PB W u a)
      ≤ 172 * ε := by
  have h := sum_content_hatMats_consistency (PB := PB) hM hfail W
  rwa [sum_content_pt W (fun u => ∑ a : F,
    (M.reg (Anc F m)).xSqNorm (hatMats PA W u a) (hatMats PB W u a))] at h

end SelfCons

/-! ## The two items of `lem:qld-helper` -/

namespace SimulPair

variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ] in
/-- The elements of a hatted point measurement are self-adjoint. -/
theorem hatMats_conjTranspose {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    [PartialOrder R] [StarOrderedRing R] [StarProper R]
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) (a : F) :
    star (hatMats P W u a) = hatMats P W u a :=
  (hatPtPOVM P W u).star_op a

variable (P : SimulPair M S K ι δ)

/-- **`lem:qld-helper`, item 1**: the evaluated marginal agrees with the opposite party's expanded
point measurement with probability at least `1 - δ_S`, on average over a uniform point. -/
theorem sum_bornProb_evalMarg_ge (W : Bas) :
    1 - δ ≤ ∑ u, uniform (Point F m) u * ∑ a : F,
      K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a)) := by
  have h := sum_bornProb_diag_eq (sum_uniform_eq_one (Point F m)) P.ψ_unit
    (fun u => evalMarg P.SA W u) (fun u => (hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one)
  have hc := P.consA W
  rw [show (∑ u, uniform (Point F m) u * ∑ a : F,
      K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a)))
      = ∑ u, uniform (Point F m) u * ∑ a : F,
        K.bornProb ((evalMarg P.SA W u).op a)
          (((hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one).op a) from rfl, h]
  linarith

/-- The cross-party deviation of the marginal from the point measurement, from item 1. -/
theorem sum_xSqNorm_evalMarg_le (W : Bas) :
    ∑ u, uniform (Point F m) u * ∑ a : F,
        K.xSqNorm ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))
      ≤ 2 * δ := by
  have hterm : ∀ u : Point F m, ∑ a : F,
      K.xSqNorm ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))
      ≤ 2 * (1 - ∑ a : F, K.bornProb ((evalMarg P.SA W u).op a)
        (ι.ΦB (hatMats S.PB W u a))) := fun u =>
    K.xSqNorm_sum_le_two_mul P.ψ_unit (evalMarg P.SA W u)
      ((hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ univ) =>
    mul_le_mul_of_nonneg_left (hterm u) (uniform_nonneg (Point F m) u)
  have hsplit : ∑ u, uniform (Point F m) u * (2 * (1 - ∑ a : F,
      K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))))
      = 2 * (∑ u, uniform (Point F m) u)
        - 2 * ∑ u, uniform (Point F m) u * ∑ a : F,
          K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsplit, sum_uniform_eq_one] at hsum
  linarith [P.sum_bornProb_evalMarg_ge W]

include P in
/-- The cross-party deviation of the two parties' expanded point measurements, read in `K`:
`lem:qld-expanded-points`, carried along the embedding. -/
theorem sum_xSqNorm_hat_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (W : Bas) :
    ∑ u, uniform (Point F m) u * ∑ a : F,
        K.xSqNorm (ι.ΦA (hatMats S.PA W u a)) (ι.ΦB (hatMats S.PB W u a))
      ≤ 172 * ε := by
  simp only [P.xSqNorm_aOp]
  exact sum_uniform_xSqNorm_hatMats_le (hm := hm) S.ψ_unit hfail W

/-- **`lem:qld-helper`, item 2**: the same-party product of the marginal with the complement of
*Alice's own* point measurement is small. -/
theorem sum_snorm_sq_evalMarg_one_sub_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (W : Bas) :
    ∑ u, uniform (Point F m) u * ∑ a : F,
        K.snorm (K.πA ((evalMarg P.SA W u).op a * (1 - ι.ΦA (hatMats S.PA W u a)))) ^ 2
      ≤ 4 * δ + 2 * (172 * ε) := by
  have hT : ∀ u : Point F m, IsPVMIn (evalMarg P.SA W u).op := fun u =>
    isPVM_evalMarg P.SA_proj W u
  have hB : ∀ u : Point F m, IsPVMIn fun a => ι.ΦB (hatMats S.PB W u a) := fun u =>
    (isPVM_hatMats S.projB W u).pushforward ι.ΦB_one
  have hterm : ∀ (u : Point F m) (a : F),
      K.snorm (K.πA ((evalMarg P.SA W u).op a * (1 - ι.ΦA (hatMats S.PA W u a)))) ^ 2
      ≤ 2 * K.xSqNorm ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))
        + 2 * K.xSqNorm (ι.ΦA (hatMats S.PA W u a)) (ι.ΦB (hatMats S.PB W u a)) := fun u a =>
    snorm_sq_aOp_mul_one_sub_le K ((hT u).star_eq a) ((hT u).idem a) ((hB u).star_eq a)
      ((hB u).idem a)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ univ) =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a (_ : a ∈ univ) => hterm u a)
      (uniform_nonneg (Point F m) u)
  have hsplit : ∑ u, uniform (Point F m) u * ∑ a : F,
      (2 * K.xSqNorm ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))
        + 2 * K.xSqNorm (ι.ΦA (hatMats S.PA W u a)) (ι.ΦB (hatMats S.PB W u a)))
      = 2 * (∑ u, uniform (Point F m) u * ∑ a : F,
          K.xSqNorm ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a)))
        + 2 * ∑ u, uniform (Point F m) u * ∑ a : F,
          K.xSqNorm (ι.ΦA (hatMats S.PA W u a)) (ι.ΦB (hatMats S.PB W u a)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsplit] at hsum
  linarith [P.sum_xSqNorm_evalMarg_le W, P.sum_xSqNorm_hat_le hfail W]

end SimulPair

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.AncTransport -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The ancilla transports across the padded state (`lem:qld-pauli-selfcons`, the exact steps)

The paper's chain for the self-consistency of the exact Pauli observables --- the step
`eq:qld-pulling-3a`, and again `eq:qld-pulling-4` --- moves a generalized Pauli from one party's
ancilla half to the other's, and calls the move `approx_0`: it is exact, because the two halves are
maximally entangled and the syndrome projectors are symmetric.

The register model has that (`BipartiteModel.reg_mirror`): a matrix `P` on the first player's
half acts on the state as `Pᵀ` on the second player's. The generalized Paulis over a field of
characteristic two are real symmetric matrices, and so are their spectral and syndrome projectors
(`proj_weylOf_transpose`, `syn_weylOf_transpose`), so the transpose costs nothing
(`stateVec_hatVec_syn`). What the chain needs is the same statement in the model `K` of a
`SimulPair`, which is not literally the register model --- the structure only provides an
embedding `ι` of the register model into it. That is enough: `ι` intertwines each player's
operators and carries the state to the state, so the vector identity is carried exactly
(`SimulPair.stateVec_ancSyn`), and so is the resolution of the identity by the matched pairs of
syndrome projectors (`SimulPair.sum_ancSyn_mulVec`).

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The matrix route read the
expanded state `hatVec ψ = expVec epr ψ` entry by entry (`stateVec_expVec_kron_one`) and carried
the transport to the padded state `Φ` as the vanishing of a squared norm, a quantity the padded
state reproduces. In the model the expanded state is the register model `M.reg (Anc F m)`, the
ancilla operator `1 ⊗ S` of the first player is `smulKron 1 S`, the transport on it is
`BipartiteModel.reg_mirror`, and the transport to `K` is the intertwining of the embedding, with no
detour through a norm.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.Weyl MIPRE.LIDT
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-! ## The symmetric ancilla projectors -/

/-- **A spectral projector of a generalized Pauli family is symmetric**: the family is real
symmetric, and the projector is a real Fourier average of it. -/
theorem proj_weylOf_transpose (W : Bas) (h : Anc F m) :
    (proj (weylOf W) h)ᵀ = proj (weylOf W) h := by
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, weylOf_transpose W a]

/-- **A syndrome projector of a generalized Pauli family is symmetric**, as a sum of spectral
projectors. -/
theorem syn_weylOf_transpose (W : Bas) (v : Anc F m) (a : F) :
    (syn (weylOf W) v a)ᵀ = syn (weylOf W) v a := by
  rw [syn_eq_synOf, synOf, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun e _ => proj_weylOf_transpose W e

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-! ## The transport, on the expanded state -/

/-- **The ancilla's syndrome projector transports across the expanded state, exactly.** The two
halves of the register model's EPR pair are maximally entangled and the syndrome projectors are
symmetric, so moving one from Alice's half to Bob's costs nothing. -/
theorem stateVec_hatVec_syn (M : BipartiteModel 𝒞 𝒜 ℬ) (W : Bas) (v : Anc F m) (a : F) :
    (M.reg (Anc F m)).π ((M.reg (Anc F m)).πA (smulKron 1 (syn (weylOf W) v a)))
        (M.reg (Anc F m)).ψ
      = (M.reg (Anc F m)).π ((M.reg (Anc F m)).πB (smulKron 1 (syn (weylOf W) v a)))
        (M.reg (Anc F m)).ψ := by
  rw [M.reg_mirror, syn_weylOf_transpose]

/-- The expanded state's transport, as the vanishing of a cross-party deviation. -/
theorem xSqNorm_hatVec_syn (M : BipartiteModel 𝒞 𝒜 ℬ) (W : Bas) (v : Anc F m) (a : F) :
    (M.reg (Anc F m)).xSqNorm (smulKron 1 (syn (weylOf W) v a))
        (smulKron 1 (syn (weylOf W) v a)) = 0 := by
  rw [BipartiteModel.xSqNorm, BipartiteModel.xNorm, StateModel.snorm, Op.snorm, map_sub,
    _root_.sub_apply, stateVec_hatVec_syn, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

/-- **The two ancilla halves resolve the identity on the expanded state** (`eq:qld-pulling-4`):
by the transport each matched pair of syndrome projectors acts as the projector on one side alone,
and those sum to the identity. -/
theorem sum_hatVec_syn_mulVec (M : BipartiteModel 𝒞 𝒜 ℬ) (W : Bas) (v : Anc F m) :
    (M.reg (Anc F m)).π (∑ a : F, (M.reg (Anc F m)).πA (smulKron 1 (syn (weylOf W) v a))
        * (M.reg (Anc F m)).πB (smulKron 1 (syn (weylOf W) v a))) (M.reg (Anc F m)).ψ
      = (M.reg (Anc F m)).ψ := by
  have hsyn := isPVM_syn (isWeylFamily_weylOf (F := F) (m := m) W) v
  have hstep : ∀ a : F,
      (M.reg (Anc F m)).π ((M.reg (Anc F m)).πA (smulKron 1 (syn (weylOf W) v a))
          * (M.reg (Anc F m)).πB (smulKron 1 (syn (weylOf W) v a))) (M.reg (Anc F m)).ψ
        = (M.reg (Anc F m)).π ((M.reg (Anc F m)).πA (smulKron 1 (syn (weylOf W) v a)))
          (M.reg (Anc F m)).ψ := fun a => by
    rw [map_mul, mul_apply_eq_comp, ← stateVec_hatVec_syn,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul, smulKron_mul, one_mul,
      hsyn.idem a]
  rw [map_sum, _root_.sum_apply, Finset.sum_congr rfl fun a _ => hstep a,
    ← _root_.sum_apply, ← map_sum, ← map_sum, ← smulKron_sum_right,
    hsyn.sum_eq_one, smulKron_one_one, map_one, map_one, one_apply_eq_self]

/-! ## The transport, in the model of a simultaneous pair measurement -/

namespace SimulPair

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ] [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

/-- **The ancilla's syndrome projector transports across the padded state, exactly.**

This is the `approx_0` step of the paper's pulling chain (`eq:qld-pulling-3a`, and again at
`eq:qld-pulling-4`), on the state the chain is actually run on. The model `K` is not the register
model, but the embedding `ι` intertwines each player's operators and carries the state to the
state, so the transport on the register model (`stateVec_hatVec_syn`) is carried exactly. -/
theorem stateVec_ancSyn (_P : SimulPair M S K ι δ) (W : Bas) (v : Anc F m) (a : F) :
    K.π (K.πA (ι.ΦA (smulKron 1 (syn (weylOf W) v a)))) K.ψ
      = K.π (K.πB (ι.ΦB (smulKron 1 (syn (weylOf W) v a)))) K.ψ := by
  rw [← ι.W_ψ, ι.intertwineA, ι.intertwineB, stateVec_hatVec_syn]

/-- **The two ancilla halves resolve the identity on the padded state** (`eq:qld-pulling-4`).
Summing the matched pairs of syndrome projectors, one on each party, leaves the state unchanged:
this is the resolution on the register model (`sum_hatVec_syn_mulVec`), carried along the
embedding. This is the step that lets the chain insert Bob's ancilla resolution. -/
theorem sum_ancSyn_mulVec (_P : SimulPair M S K ι δ) (W : Bas) (v : Anc F m) :
    K.π (∑ a : F, K.πA (ι.ΦA (smulKron 1 (syn (weylOf W) v a)))
        * K.πB (ι.ΦB (smulKron 1 (syn (weylOf W) v a)))) K.ψ = K.ψ := by
  rw [← ι.W_ψ, ι.toLocalIsometry.intertwine_sum, sum_hatVec_syn_mulVec]

end SimulPair

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.Multilinear -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The mass at non-multilinear outcomes (`lem:qld-exact-paulis`, the approximate half)

The Pauli construction of `MIPRE/Background/QLD/ExactPauli.lean` reads an outcome `g` of the
simultaneous measurement through the *multilinear interpolant* of its values on the boolean cube,
`Coded(g) · ind_m(u)`, rather than through `g(u)` itself. The two agree exactly when `g` is
multilinear and not otherwise, so the construction is consistent with the strategy's point
measurement up to the mass the simultaneous measurement puts on non-multilinear outcomes.

That mass is what the paper's `lem:qld-construct-the-paulis` bounds, in an argument it repaired
twice. The repair is to compare the outcome not with the point measurement --- whose label depends
on the sampled point --- but with a projective family indexed by **cube data**, which does not.
Then the point is independent of the operators, and Schwartz--Zippel applies in the direction it
is true in: two distinct polynomials of total degree `md` *agree* on at most an `md/q` fraction.

This file is the aggregation step, stated so that its two inputs are visible: a lower bound on the
agreement with the cube-data family, and a uniform bound on the probability that a bad outcome
agrees with any one of its labels.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The pair measurement is a
`SimulPair M S K ι δ` of a projective strategy `S` of a bipartite model `M`: its marginals are POVMs
in `K`'s first algebra, and the second player's expanded measurements --- the hatted point
measurement and the hatted Pauli basis measurement `hatPauli`, POVMs of the register model
`M.reg (Anc F m)` --- are read in `K` through the embedding `ι`. The aggregation and substitution
steps are stated in any bipartite model; the squared distance they meet is carried from the
register model to `K` exactly (`SimulPair.normSq_stateVecB_aOp`). The projectivity of the
strategy, a hypothesis of the matrix statements, is a field of `S`.
-/

noncomputable section

namespace MIPRE

open Finset

section Mass

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable {G K X : Type*} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Fintype X]
  [DecidableEq X]

omit [DecidableEq K] [DecidableEq X] in
/-- **The aggregation step.** `S` is a projective measurement of one player and `N` one of the
other, `val` and `ev` two labellings by a field element at each question, and the agreement of `S`
with `N` under matching labels is at least `1 - η`. If off a set `ML` every outcome of `S` matches
every label of `N` with probability at most `c`, the mass of `S` off `ML` is at most `η + c`. -/
theorem sum_mass_off_le {F : Type*} [DecidableEq F] {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∑ x, μ x = 1) {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1) {S : G → 𝒜}
    (hS : IsPVMIn S) {N : K → ℬ} (hN : IsPVMIn N) (val : K → X → F) (ev : G → X → F)
    {ML : Finset G} {η c : ℝ} (hc : 0 ≤ c)
    (hlow : 1 - η ≤ ∑ g, ∑ x, μ x
      * ∑ k ∈ univ.filter fun k => val k x = ev g x, M.bornProb (S g) (N k))
    (hagree : ∀ g ∉ ML, ∀ k, ∑ x, μ x * (if val k x = ev g x then (1 : ℝ) else 0) ≤ c) :
    ∑ g ∈ univ \ ML, M.bornProb (S g) 1 ≤ η + c := by
  classical
  set Sw : G → ℝ := fun g => M.bornProb (S g) 1 with hSw
  set Tw : G → ℝ := fun g => ∑ x, μ x
    * ∑ k ∈ univ.filter fun k => val k x = ev g x, M.bornProb (S g) (N k) with hTw
  have hpos : ∀ (g : G) (k : K), 0 ≤ M.bornProb (S g) (N k) := fun g k =>
    M.bornProb_nonneg (hS.nonneg g) (hN.nonneg k)
  have hfull : ∀ g, ∑ k, M.bornProb (S g) (N k) = Sw g := fun g => by
    rw [hSw, ← M.bornProb_sum_right, hN.sum_eq_one]
  have hS0 : ∀ g, 0 ≤ Sw g := fun g => by
    rw [← hfull g]
    exact Finset.sum_nonneg fun k _ => hpos g k
  -- the total mass is one
  have hsum : ∑ g, Sw g = 1 := by
    rw [hSw]
    simp only []
    rw [← M.bornProb_sum_left, hS.sum_eq_one, M.bornProb_one_one hM]
  -- `T` is dominated by `S`
  have hdom : ∀ g, Tw g ≤ Sw g := fun g => by
    have hx : ∀ x : X, (∑ k ∈ univ.filter fun k => val k x = ev g x, M.bornProb (S g) (N k))
        ≤ Sw g := fun x => by
      rw [← hfull g]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k _ _ => hpos g k
    calc Tw g ≤ ∑ x, μ x * Sw g :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hμ0 x)
      _ = Sw g := by rw [← Finset.sum_mul, hμ, one_mul]
  -- off `ML` it is dominated by `c` times `S`
  have hoff : ∀ g ∉ ML, Tw g ≤ c * Sw g := fun g hg => by
    have hswap : Tw g = ∑ k, (∑ x, μ x * (if val k x = ev g x then (1 : ℝ) else 0))
        * M.bornProb (S g) (N k) := by
      rw [hTw]
      simp only [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hswap, ← hfull g, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hagree g hg k) (hpos g k)
  exact MIPRE.QLD.nonMultilinear_mass_le hS0 hsum hdom hoff hc hlow

omit [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] [Fintype G]
  [DecidableEq G] [Fintype K] [DecidableEq K] [DecidableEq X] in
/-- **The averaged substitution estimate.** Against a projective family at each question, an
agreement with any family of the other player is bounded by the root of that family's average
weight: Cauchy--Schwarz at each question, then Jensen for the average. -/
theorem abs_sum_weighted_bornProb_le {C : Type*} [Fintype C] {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ : ∑ x, μ x = 1) {M : BipartiteModel 𝒞 𝒜 ℬ} (hM : ‖M.ψ‖ = 1) {T : X → C → 𝒜}
    (hT : ∀ x, IsPVMIn (T x)) (D : X → C → ℬ) :
    |∑ x, μ x * ∑ c, M.bornProb (T x c) (D x c)|
      ≤ Real.sqrt (∑ x, μ x * ∑ c, M.swap.stateSqNorm (D x c)) := by
  have hx : ∀ x, |∑ c, M.bornProb (T x c) (D x c)|
      ≤ Real.sqrt (∑ c, M.swap.stateSqNorm (D x c)) := fun x =>
    QLD.abs_sum_bornProb_le hM (hT x) (D x)
  have h1 : |∑ x, μ x * ∑ c, M.bornProb (T x c) (D x c)|
      ≤ ∑ x, μ x * Real.sqrt (∑ c, M.swap.stateSqNorm (D x c)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (hμ0 x)]
    exact mul_le_mul_of_nonneg_left (hx x) (hμ0 x)
  exact h1.trans (sum_weighted_sqrt_le μ _ hμ0 hμ
    fun x => Finset.sum_nonneg fun c _ => M.swap.stateSqNorm_nonneg _)

omit [Fintype X] [DecidableEq X] [DecidableEq G] [DecidableEq K] in
/-- **Grouping an agreement by the common label.** Summing the Born probabilities of all outcome
pairs whose labels match is the same as summing the two coarse-grained measurements against each
other at each label. This is what lets the helper's agreement, which is stated at an outcome in
`F_q`, be read as an agreement between the polynomial-indexed marginal and a point-independent
family of the other player. -/
theorem sum_filter_bornProb_eq {C : Type*} [Fintype C] [DecidableEq C]
    (M : BipartiteModel 𝒞 𝒜 ℬ) (S : POVMIn G 𝒜) (N : POVMIn K ℬ) (ev : G → C) (val : K → C) :
    ∑ g, ∑ k ∈ univ.filter fun k => val k = ev g, M.bornProb (S.op g) (N.op k)
      = ∑ c, M.bornProb ((S.map ev).op c) ((N.map val).op c) := by
  classical
  have hc : ∀ c : C, M.bornProb ((S.map ev).op c) ((N.map val).op c)
      = ∑ g ∈ univ.filter fun g => ev g = c, ∑ k ∈ univ.filter fun k => val k = c,
          M.bornProb (S.op g) (N.op k) := by
    intro c
    rw [POVMIn.map_op, POVMIn.map_op, M.bornProb_sum_left]
    exact Finset.sum_congr rfl fun g _ => M.bornProb_sum_right _ _ _
  rw [← Finset.sum_fiberwise (univ : Finset G) ev
      (fun g => ∑ k ∈ univ.filter fun k => val k = ev g, M.bornProb (S.op g) (N.op k)),
    Finset.sum_congr rfl fun c (_ : c ∈ univ) => hc c]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g hg => by
    rw [(Finset.mem_filter.mp hg).2]

omit [Fintype X] [DecidableEq X] [DecidableEq G] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [Fintype K] [DecidableEq K] in
/-- **Reading a coarse-grained measurement against a family indexed by the labels** is reading the
original measurement against the family at its own label. -/
theorem sum_bornProb_map_eq {C : Type*} [Fintype C] [DecidableEq C] (M : BipartiteModel 𝒞 𝒜 ℬ)
    (S : POVMIn G 𝒜) (ev : G → C) (N : C → ℬ) :
    ∑ c, M.bornProb ((S.map ev).op c) (N c) = ∑ g, M.bornProb (S.op g) (N (ev g)) := by
  classical
  have hc : ∀ c : C, M.bornProb ((S.map ev).op c) (N c)
      = ∑ g ∈ univ.filter fun g => ev g = c, M.bornProb (S.op g) (N c) := fun c => by
    rw [POVMIn.map_op, M.bornProb_sum_left]
  have h2 : ∑ c, ∑ g ∈ univ.filter fun g => ev g = c, M.bornProb (S.op g) (N c)
      = ∑ g, M.bornProb (S.op g) (N (ev g)) := by
    rw [← Finset.sum_fiberwise (univ : Finset G) ev
      fun g => M.bornProb (S.op g) (N (ev g))]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g hg => by
      rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl fun c (_ : c ∈ univ) => hc c, h2]

omit [DecidableEq X] in
/-- **Averaging a pointwise bound on a difference.** -/
theorem abs_sum_weighted_sub_le {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : ∑ x, μ x = 1)
    (f g : X → ℝ) {B : ℝ} (h : ∀ x, |f x - g x| ≤ B) :
    |∑ x, μ x * f x - ∑ x, μ x * g x| ≤ B := by
  have hrw : (∑ x, μ x * f x) - ∑ x, μ x * g x = ∑ x, μ x * (f x - g x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hrw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ x : X, |μ x * (f x - g x)| ≤ μ x * B := fun x => by
    rw [abs_mul, abs_of_nonneg (hμ0 x)]
    exact mul_le_mul_of_nonneg_left (h x) (hμ0 x)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.sum_mul, hμ, one_mul]

end Mass

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl MvPolynomial
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Multilinear outcomes, and Schwartz--Zippel against every cube datum at once -/

section ML

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- **A multilinear outcome**: every monomial has each exponent at most one, so the outcome is its
own multilinear interpolant. -/
def IsML (g : LowIndDegPoly (F := F) (m := m) (d := d)) : Prop :=
  ∀ e : Fin m → Fin (d + 1), g e ≠ 0 → ∀ i, (e i : ℕ) ≤ 1

instance : DecidablePred (IsML (F := F) (m := m) (d := d)) := fun g =>
  inferInstanceAs (Decidable (∀ e : Fin m → Fin (d + 1), g e ≠ 0 → ∀ i, (e i : ℕ) ≤ 1))

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- A non-multilinear outcome has an individual degree above one, so it is distinct from the
interpolant of every cube datum. -/
theorem not_degreeOf_le_one_of_not_isML {g : LowIndDegPoly (F := F) (m := m) (d := d)}
    (hg : ¬ IsML g) : ¬ ∀ i, g.toMv.degreeOf i ≤ 1 := by
  unfold IsML at hg
  push Not at hg
  obtain ⟨e, he, i, hi⟩ := hg
  intro hall
  have hmem : expFinsupp e ∈ g.toMv.support := by
    rw [MvPolynomial.mem_support_iff, LowIndDegPoly.coeff_toMv]
    exact he
  have hlt : g.toMv.degreeOf i < 2 := lt_of_le_of_lt (hall i) (by norm_num)
  rw [MvPolynomial.degreeOf_lt_iff (by norm_num)] at hlt
  have := hlt _ hmem
  rw [expFinsupp_apply] at this
  omega

/-- **Schwartz--Zippel, in the direction the repair needs**: a non-multilinear outcome agrees with
the interpolant of a cube datum at a uniform point with probability at most `md/q`, and the bound
does not depend on the datum. -/
theorem sum_uniform_agree_ldEnc_le (hd : 1 ≤ d)
    {g : LowIndDegPoly (F := F) (m := m) (d := d)} (hg : ¬ IsML g) (k : Anc F m) :
    ∑ u, uniform (Point F m) u
        * (if dotF k (indVec u) = g.eval u then (1 : ℝ) else 0)
      ≤ (m : ℝ) * d / Fintype.card F := by
  have hsz := prob_agree_ldEnc_le_of_not_multilinear (g := g.toMv)
    (LowIndDegPoly.degreeOf_toMv_le g) hd (not_degreeOf_le_one_of_not_isML hg) k
  have hset : (univ.filter fun u : Point F m => dotF k (indVec u) = g.eval u)
      = agree g.toMv (ldEnc k) := by
    ext u
    rw [mem_filter, mem_agree, dotF_indVec, LowIndDegPoly.eval_toMv]
    simp only [mem_univ, true_and]
    exact eq_comm
  simp only [uniform]
  rw [← Finset.mul_sum, Finset.sum_boole, hset, Fintype.card_fun, Fintype.card_fin]
  push_cast at hsz ⊢
  rw [inv_mul_eq_div]
  exact hsz

/-! ## Outcomes the Pauli construction reads correctly

`mTilde` labels the outcome `g` not by `g(u)` but by `\coded(g) . ind_m(u)`, the value at `u` of
the low-degree encoding of `g`'s values on the boolean cube. The two agree exactly on the outcomes
that *are* their own encoding, and the appendix's repair is to bound the mass off that set. `IsML`
is the syntactic version of the set; `IsInterp` is the semantic one, and it is the one the
construction needs, because it is also what makes Schwartz--Zippel apply off it. -/

/-- **The cube data of an outcome**: its values on `{0,1}^m`, the paper's `\coded(g)`. -/
def cubeData (g : LowIndDegPoly (F := F) (m := m) (d := d)) : Anc F m :=
  fun y => g.eval (pt y)

/-- **An outcome that is the low-degree encoding of its own cube data.** -/
def IsInterp (g : LowIndDegPoly (F := F) (m := m) (d := d)) : Prop :=
  g.toMv = ldEnc (cubeData g)

instance : DecidablePred (IsInterp (F := F) (m := m) (d := d)) := fun g =>
  inferInstanceAs (Decidable (g.toMv = ldEnc (cubeData g)))

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- The cube data of an encoding is the data it encodes. -/
theorem cubeData_eq_of_eq_ldEnc {g : LowIndDegPoly (F := F) (m := m) (d := d)} {k : Anc F m}
    (h : g.toMv = ldEnc k) : cubeData g = k :=
  funext fun y => by rw [cubeData, ← LowIndDegPoly.eval_toMv, h, eval_ldEnc]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- So being *some* encoding is being one's own. -/
theorem isInterp_of_exists {g : LowIndDegPoly (F := F) (m := m) (d := d)}
    (h : ∃ k : Anc F m, g.toMv = ldEnc k) : IsInterp g := by
  obtain ⟨k, hk⟩ := h
  rw [IsInterp, cubeData_eq_of_eq_ldEnc hk]
  exact hk

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- An outcome that is not an interpolant is distinct from the encoding of *every* cube datum,
which is what makes the Schwartz--Zippel bound below uniform in the datum. -/
theorem ne_ldEnc_of_not_isInterp {g : LowIndDegPoly (F := F) (m := m) (d := d)}
    (hg : ¬ IsInterp g) (k : Anc F m) : g.toMv ≠ ldEnc k :=
  fun h => hg (isInterp_of_exists ⟨k, h⟩)

/-- **On an interpolant the construction's label is the outcome's own value**, which is exactly
why the substitution is free there. -/
theorem dotF_cubeData_indVec {g : LowIndDegPoly (F := F) (m := m) (d := d)} (hg : IsInterp g)
    (u : Point F m) : dotF (cubeData g) (indVec u) = g.eval u := by
  rw [dotF_indVec, ← hg, LowIndDegPoly.eval_toMv]

/-- **Schwartz--Zippel off the interpolants**, uniformly in the cube datum. -/
theorem sum_uniform_agree_ldEnc_le_of_not_isInterp (hd : 1 ≤ d)
    {g : LowIndDegPoly (F := F) (m := m) (d := d)} (hg : ¬ IsInterp g) (k : Anc F m) :
    ∑ u, uniform (Point F m) u
        * (if dotF k (indVec u) = g.eval u then (1 : ℝ) else 0)
      ≤ (m : ℝ) * d / Fintype.card F := by
  have hsz := prob_agree_le_individualDegree (ne_ldEnc_of_not_isInterp hg k)
    (LowIndDegPoly.degreeOf_toMv_le g) fun i => (degreeOf_ldEnc_le k i).trans hd
  have hset : (univ.filter fun u : Point F m => dotF k (indVec u) = g.eval u)
      = agree g.toMv (ldEnc k) := by
    ext u
    rw [mem_filter, mem_agree, dotF_indVec, LowIndDegPoly.eval_toMv]
    simp only [mem_univ, true_and]
    exact eq_comm
  simp only [uniform]
  rw [← Finset.mul_sum, Finset.sum_boole, hset, Fintype.card_fun, Fintype.card_fin]
  push_cast at hsz ⊢
  rw [inv_mul_eq_div]
  exact hsz

end ML


/-! ## The marginal indexed by polynomials

`evalMarg` reads the pair measurement's `W` component through its value at the sampled point, so
the family it names depends on the point. The repaired argument needs a family that does not: the
Schwartz--Zippel bound is applied to a *fixed* outcome operator against a point drawn afterwards.
`polyMarg` is that family, and `evalMarg` is its coarse-graining at each point. -/

section PolyMarg

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- **The `W` marginal of a pair measurement, indexed by polynomials.** -/
def polyMarg (S : POVMIn (PolyPair F m d) R) (W : Bas) :
    POVMIn (LowIndDegPoly (F := F) (m := m) (d := d)) R :=
  S.map (PolyPair.proj W)

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- The evaluated marginal is the polynomial marginal read at the point. -/
theorem evalMarg_eq_map_polyMarg (S : POVMIn (PolyPair F m d) R) (W : Bas) (u : Point F m) :
    evalMarg S W u = (polyMarg S W).map fun g => g.eval u :=
  (POVMIn.map_map S (PolyPair.proj W) fun g => g.eval u).symm

omit [Field F] [Algebra (ZMod 2) F] [NeZero m] in
/-- The polynomial marginal of a projective pair measurement is projective. -/
theorem isPVM_polyMarg {S : POVMIn (PolyPair F m d) R} (hS : IsPVMIn S.op) (W : Bas) :
    IsPVMIn (polyMarg S W).op :=
  POVMIn.isPVMIn_map hS _

end PolyMarg

/-! ## The mass the simultaneous measurement puts on non-multilinear outcomes -/

section Bad

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

/-- **The hatted Pauli family is projective**: a product of two projective measurements, coarse
grained along the sum of their outcomes. -/
theorem isPVM_hatPauli {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    [PartialOrder R] [StarOrderedRing R] [StarProper R]
    {P : Question F m → POVMIn (Answer F m d) R} (hP : ∀ q, IsPVMIn (P q).op) (W : Bas) :
    IsPVMIn (hatPauli P W).op :=
  POVMIn.isPVMIn_map (isPVMIn_kronIn (POVMIn.isPVMIn_map (hP _) _) _ _) _

/-- An element of a coarse-graining of a pushed-forward POVM is the image of the element of the
coarse-graining. -/
private theorem map_pushforward_op {R R' Y Z : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [PartialOrder R] [StarOrderedRing R] [Ring R'] [StarRing R'] [Algebra ℂ R'] [PartialOrder R']
    [StarOrderedRing R'] [Fintype Y] [Fintype Z] [DecidableEq Z] (P : POVMIn Y R)
    (f : R →⋆ₙₐ[ℂ] R') (hf : f 1 = 1) (g : Y → Z) (z : Z) :
    ((P.pushforward f hf).map g).op z = f ((P.map g).op z) := by
  rw [POVMIn.map_op, POVMIn.map_op, map_sum]
  rfl

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']

namespace SimulPair

variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

variable (P : SimulPair M S K ι δ)

/-- **The substitution.** Replacing Bob's expanded point measurement by the point-independent
hatted Pauli family inside the helper's agreement costs `sqrt (688 eps)`: one Cauchy--Schwarz at
each point against Alice's projective marginal, then Jensen for the average over points. -/
theorem sum_bornProb_hatPauli_ge {ε : ℝ} (hfail : 1 - S.value ≤ ε) (W : Bas) :
    1 - δ - Real.sqrt (688 * ε) ≤ ∑ u, uniform (Point F m) u * ∑ a : F,
      K.bornProb ((evalMarg P.SA W u).op a)
        (ι.ΦB (((hatPauli S.PB W).map fun k => dotF k (indVec u)).op a)) := by
  classical
  have hT : ∀ u : Point F m, IsPVMIn (evalMarg P.SA W u).op := fun u =>
    isPVM_evalMarg P.SA_proj W u
  -- the hatted Pauli family, read at the point, is the convolution the closeness bound names
  have hC : ∀ (u : Point F m) (a : F),
      ((hatPauli S.PB W).map fun k => dotF k (indVec u)).op a
        = ((kronIn ((S.PB (.pauli W)).map (rdPauli u)) (synPOVM W u) (isPVM_synPOVM W u)).map
            fun p => p.1 + p.2).op a := fun u a => by rw [hatPauli_map]
  set D : Point F m → F → Matrix (Anc F m) (Anc F m) ℬ := fun u a =>
    hatMats S.PB W u a - ((hatPauli S.PB W).map fun k => dotF k (indVec u)).op a with hD
  -- the two agreements differ by the Born probabilities of the difference
  have hsplit : ∀ (u : Point F m) (a : F),
      K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a))
        = K.bornProb ((evalMarg P.SA W u).op a)
            (ι.ΦB (((hatPauli S.PB W).map fun k => dotF k (indVec u)).op a))
          + K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (D u a)) := by
    intro u a
    rw [hD, map_sub, K.bornProb_sub_right]
    ring
  -- Cauchy--Schwarz, averaged
  have hcs : |∑ u, uniform (Point F m) u * ∑ a : F,
      K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (D u a))|
      ≤ Real.sqrt (∑ u, uniform (Point F m) u * ∑ a : F, K.swap.stateSqNorm (ι.ΦB (D u a))) :=
    MIPRE.abs_sum_weighted_bornProb_le (uniform_nonneg (Point F m))
      (sum_uniform_eq_one (Point F m)) P.ψ_unit hT _
  -- the squared distance is the one on the expanded state, and it is at most `688 eps`
  have hnorm : ∀ (u : Point F m) (a : F),
      K.swap.stateSqNorm (ι.ΦB (D u a)) = (M.reg (Anc F m)).swap.stateSqNorm (D u a) :=
    fun u a => P.normSq_stateVecB_aOp _
  have h688 : ∑ u, uniform (Point F m) u * ∑ a : F,
      (M.reg (Anc F m)).swap.stateSqNorm (D u a) ≤ 688 * ε := by
    have h := sum_normSq_hat_point_sub_pauli_le (PB := S.PB) (hm := hm) S.ψ_unit hfail W
    rw [sum_content_pt W fun u => ∑ a : F, (M.reg (Anc F m)).swap.stateSqNorm
      ((hatPtPOVM S.PB W u).op a
        - ((kronIn ((S.PB (.pauli W)).map (rdPauli u)) (synPOVM W u) (isPVM_synPOVM W u)).map
            fun p => p.1 + p.2).op a)] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    simp only [hD, hC u a, hatMats]
  -- assemble
  have hlow := P.sum_bornProb_evalMarg_ge W
  rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by
    rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => hsplit u a, Finset.sum_add_distrib,
      mul_add]] at hlow
  rw [Finset.sum_add_distrib] at hlow
  have habs := abs_le.mp (hcs.trans (Real.sqrt_le_sqrt
    (le_trans (le_of_eq (Finset.sum_congr rfl fun u _ =>
      congrArg _ (Finset.sum_congr rfl fun a _ => hnorm u a))) h688)))
  linarith [habs.1, habs.2]

/-- **The mass off a set of outcomes**, the critical step of `lem:qld-construct-the-paulis`.
Alice's polynomial-indexed marginal agrees, at a point sampled *after* the operators are fixed,
with the point-independent hatted Pauli family; if off `ML` an outcome can agree with any one cube
datum with probability at most `c`, the mass the marginal puts off `ML` is at most the sum of the
two errors. -/
theorem sum_bornProb_off_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (W : Bas)
    {ML : Finset (LowIndDegPoly (F := F) (m := m) (d := d))} {c : ℝ} (hc : 0 ≤ c)
    (hagree : ∀ g ∉ ML, ∀ k : Anc F m, ∑ u, uniform (Point F m) u
      * (if dotF k (indVec u) = g.eval u then (1 : ℝ) else 0) ≤ c) :
    ∑ g ∈ univ \ ML, K.bornProb ((polyMarg P.SA W).op g) 1
      ≤ (δ + Real.sqrt (688 * ε)) + c := by
  classical
  -- the agreement at a point, regrouped as a sum over matching outcome pairs
  have hreg : ∀ u : Point F m,
      (∑ g, ∑ k ∈ univ.filter fun k => dotF k (indVec u) = g.eval u,
          K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB ((hatPauli S.PB W).op k)))
        = ∑ a : F, K.bornProb ((evalMarg P.SA W u).op a)
            (ι.ΦB (((hatPauli S.PB W).map fun k => dotF k (indVec u)).op a)) := by
    intro u
    have h := MIPRE.sum_filter_bornProb_eq K (polyMarg P.SA W)
      ((hatPauli S.PB W).pushforward ι.ΦB ι.ΦB_one) (fun g => g.eval u)
      fun k => dotF k (indVec u)
    simp only [POVMIn.pushforward_op, map_pushforward_op] at h
    rw [h, ← evalMarg_eq_map_polyMarg]
  -- the helper's agreement, after the substitution, in the shape the aggregation consumes
  have hlow : 1 - (δ + Real.sqrt (688 * ε))
      ≤ ∑ g, ∑ u, uniform (Point F m) u
          * ∑ k ∈ univ.filter fun k => dotF k (indVec u) = g.eval u,
            K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB ((hatPauli S.PB W).op k)) := by
    have h := P.sum_bornProb_hatPauli_ge hfail W
    rw [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [← hreg u]] at h
    simp only [Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum] at h
    linarith
  exact MIPRE.sum_mass_off_le (uniform_nonneg (Point F m)) (sum_uniform_eq_one (Point F m))
    P.ψ_unit (isPVM_polyMarg P.SA_proj W) ((isPVM_hatPauli S.projB W).pushforward ι.ΦB_one)
    (fun k u => dotF k (indVec u)) (fun g u => g.eval u) hc hlow hagree

/-- **The mass at non-multilinear outcomes.** -/
theorem sum_bornProb_not_isML_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d) (W : Bas) :
    ∑ g ∈ univ \ univ.filter (IsML (F := F) (m := m) (d := d)),
        K.bornProb ((polyMarg P.SA W).op g) 1
      ≤ (δ + Real.sqrt (688 * ε)) + (m : ℝ) * d / Fintype.card F :=
  P.sum_bornProb_off_le hfail W (by positivity)
    fun g hg k => sum_uniform_agree_ldEnc_le hd (by simpa using hg) k

/-- **The mass at outcomes that are not the encoding of their own cube data** --- the form the
Pauli construction consumes, since it is exactly off this set that its label differs from the
outcome's own value. -/
theorem sum_bornProb_not_isInterp_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d)
    (W : Bas) :
    ∑ g ∈ univ \ univ.filter (IsInterp (F := F) (m := m) (d := d)),
        K.bornProb ((polyMarg P.SA W).op g) 1
      ≤ (δ + Real.sqrt (688 * ε)) + (m : ℝ) * d / Fintype.card F :=
  P.sum_bornProb_off_le hfail W (by positivity)
    fun g hg k => sum_uniform_agree_ldEnc_le_of_not_isInterp hd (by simpa using hg) k

/-- The helper's agreement, regrouped by the outcome polynomial rather than by its value. -/
theorem sum_bornProb_polyMarg_ge (W : Bas) :
    1 - δ ≤ ∑ u, uniform (Point F m) u * ∑ g,
      K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u))) := by
  have h := P.sum_bornProb_evalMarg_ge W
  have hu : ∀ u : Point F m,
      (∑ a : F, K.bornProb ((evalMarg P.SA W u).op a) (ι.ΦB (hatMats S.PB W u a)))
        = ∑ g, K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u))) := by
    intro u
    rw [evalMarg_eq_map_polyMarg]
    exact MIPRE.sum_bornProb_map_eq K (polyMarg P.SA W) (fun g => g.eval u)
      fun a => ι.ΦB (hatMats S.PB W u a)
  rwa [Finset.sum_congr rfl fun u (_ : u ∈ univ) => by rw [hu u]] at h

/-- **`lem:qld-exact-paulis`, item 1, as the agreement the appendix's chain establishes.**

`mTilde` reads the outcome `g` through the value at `u` of the encoding of its cube data,
`\coded(g) . ind_m(u)`, and not through `g(u)`; expanding its definition and contracting the
generalized Pauli on the opposite party's ancilla against the strategy's point measurement turns
the agreement of `mTilde` with `M^{(Point,W),u}` into the left-hand side below. It differs from
the helper's agreement only at outcomes that are not their own encoding, where the two labels can
differ, and each term is at most the outcome's own weight; so twice the mass off the interpolants
pays for the substitution. -/
theorem sum_bornProb_cubeData_ge {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d) (W : Bas) :
    1 - (δ + 2 * ((δ + Real.sqrt (688 * ε)) + (m : ℝ) * d / Fintype.card F))
      ≤ ∑ u, uniform (Point F m) u * ∑ g,
          K.bornProb ((polyMarg P.SA W).op g)
            (ι.ΦB (hatMats S.PB W u (dotF (cubeData g) (indVec u)))) := by
  classical
  -- each term is at most the outcome's own weight
  have habs : ∀ (g : LowIndDegPoly (F := F) (m := m) (d := d)) (u : Point F m) (a : F),
      |K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u a))|
        ≤ K.bornProb ((polyMarg P.SA W).op g) 1 := by
    intro g u a
    have h0 : 0 ≤ K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u a)) :=
      K.bornProb_nonneg ((polyMarg P.SA W).op_nonneg g)
        (((hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one).op_nonneg a)
    rw [abs_of_nonneg h0]
    exact bornProb_mono_right K ((polyMarg P.SA W).op_nonneg g)
      (((hatPtPOVM S.PB W u).pushforward ι.ΦB ι.ΦB_one).op_le_one a)
  -- and the two labels agree on the interpolants
  have hbd : ∀ u : Point F m,
      |(∑ g, K.bornProb ((polyMarg P.SA W).op g)
            (ι.ΦB (hatMats S.PB W u (dotF (cubeData g) (indVec u)))))
          - ∑ g, K.bornProb ((polyMarg P.SA W).op g) (ι.ΦB (hatMats S.PB W u (g.eval u)))|
        ≤ 2 * ∑ g ∈ univ \ univ.filter (IsInterp (F := F) (m := m) (d := d)),
            K.bornProb ((polyMarg P.SA W).op g) 1 := fun u =>
    sum_sub_le_of_eq_on
      (fun g hg => by rw [dotF_cubeData_indVec (Finset.mem_filter.mp hg).2 u])
      (fun g => habs g u _) fun g => habs g u _
  have havg := MIPRE.abs_sum_weighted_sub_le (uniform_nonneg (Point F m))
    (sum_uniform_eq_one (Point F m))
    (fun u => ∑ g, K.bornProb ((polyMarg P.SA W).op g)
      (ι.ΦB (hatMats S.PB W u (dotF (cubeData g) (indVec u)))))
    (fun u => ∑ g, K.bornProb ((polyMarg P.SA W).op g)
      (ι.ΦB (hatMats S.PB W u (g.eval u)))) hbd
  have h2 := abs_le.mp havg
  have hlow := P.sum_bornProb_polyMarg_ge W
  have hmass := P.sum_bornProb_not_isInterp_le hfail hd W
  linarith [h2.1, h2.2]

end SimulPair

end Bad

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.MTilde -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Item 1 of `lem:qld-exact-paulis`, read as `M~` (the paper's `eq:tilde_M`)

`MIPRE/Background/QLD/Multilinear.lean` proves the agreement the appendix's chain establishes,

`E_u sum_g <S^W_g (x) M^(Point,W),u_{coded(g).ind_m(u)}> >= 1 - delta_S - 2 (mass off the good
set)`,

as a sum over the *outcomes* of the simultaneous measurement. The paper states the same thing as a
closeness between two **measurements**: `M~^{W,ind_m(u)}_a`, an operator on one party, and the
strategy's `(Point, W)` measurement on the other. This file is that reading.

## Why it is a change of cut and not a new estimate

The paper's expanded state is
`|psi-hat> = |psi>_{A B} (x) |EPR>_{A' A''} (x) |EPR>_{B' B''}`, with `A' A''` a maximally
entangled pair *local to Alice* and `B' B''` one local to Bob, and it is read along two cuts,
`A A' | B A''` and `B B' | A B''` --- one per orientation of `lem:qld-simultaneous`. Neither cut is
the physical one: each splits a local pair. The first cut of the physical model (`cut1`) is one
such cut, and it is all `lem:qld-simultaneous` and `lem:qld-helper` need, since each uses one
orientation at a time.

`M~^{W,u-tilde}_a = sum_g S-hat^W_g (x) tau^W_{coded(g) . u-tilde - a}(u-tilde)` is different: it
wants the pair measurement and the generalized Pauli on *disjoint registers of one party*,
`A A'` and `A''`. In the first cut the register `A''` sits with the opposite party. So writing
`M~` as a single operator of one player is reading the same registers along a third cut,
`A A' A'' | B`, which is the physical model `phys` itself; every Born probability transports
across it by the reading lemmas `cut1_πA` and `cut1_πB` of the first cut
(`phys_bornProb_compHom_smulKron`). No second entangled pair and no new estimate are involved.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The pair measurement is the
`SA` of a `SimulPair M S K ι δ`, a projective measurement in the first algebra `𝒜'` of the model
`K`; `mTilde` and `wTilde` of `ExactPauli.lean` are taken over that algebra, so `mTildeAt` and
`wTildeAt` are matrices over `𝒜'` on the register `Anc F m` (register outer, `smulKron`). For a
pair measurement on the first cut of the physical state (`CutSimul N S K δ`), `𝒜'` is the matrices
over `𝒜` on `(Ea, A')`, and `compHom` of `mTildeAt` is an operator of the physical model's first
player on `(A'', (Ea, A'))`: that is the matrix `mVec` reading, whose state is now the physical
state, and whose regrouping `regroupVec` is the reading lemma of the first cut. The strategy's
point measurement is read in the physical model with the registers inert (`physInert`).
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## `mTilde` is a projective measurement -/

section PVM

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Fintype G] [DecidableEq G]
  {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]

/-- `mTilde` is block diagonal along the pair measurement, so `sTensor_mul` applies to it. -/
theorem mTilde_eq_sTensor (S : G × G → R) (pi : G × G → G) (cd : G → (n → F))
    (w : (n → F) → Matrix (n → F) (n → F) ℂ) (u : n → F) (a : F) :
    mTilde S pi cd w u a = sTensor S fun p => syn w u (dotF (cd (pi p)) u + a) :=
  mTilde_eq_sum S pi cd w u a

/-- **The measurement `M~^{W,u}` is projective.** Its elements multiply factorwise because the
pair measurement is projective, and factorwise they are the ancilla's syndrome projectors. -/
theorem isPVM_mTilde [StarModule ℂ R] {S : G × G → R} (hS : IsPVMIn S) (pi : G × G → G)
    (cd : G → (n → F)) {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w)
    (u : n → F) : IsPVMIn (mTilde S pi cd w u) where
  star_eq a := by
    rw [mTilde_eq_sTensor, sTensor_conjTranspose hS]
    exact congrArg (sTensor S) (funext fun _ => (isPVM_syn hw u).isSelfAdjoint _)
  idem a := by
    rw [mTilde_eq_sTensor, sTensor_mul hS]
    exact congrArg (sTensor S) (funext fun _ => (isPVM_syn hw u).idem _)
  sum_eq_one := by
    have hone : ∀ c : F, (∑ a : F, syn w u (c + a)) = 1 := fun c => by
      rw [← (isPVM_syn hw u).sum_eq_one]
      exact Equiv.sum_comp (Equiv.addLeft c) fun b => syn w u b
    rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => mTilde_eq_sTensor S pi cd w u a,
      show (∑ a : F, sTensor S fun p => syn w u (dotF (cd (pi p)) u + a))
          = sTensor S fun p => ∑ a : F, syn w u (dotF (cd (pi p)) u + a) from by
        show (∑ a : F, ∑ p, smulKron (S p) (syn w u (dotF (cd (pi p)) u + a)))
          = ∑ p, smulKron (S p) (∑ a : F, syn w u (dotF (cd (pi p)) u + a))
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (kron_sum univ _ _).symm,
      show (fun p => ∑ a : F, syn w u (dotF (cd (pi p)) u + a))
          = fun _ : G × G => (1 : Matrix (n → F) (n → F) ℂ) from
        funext fun p => hone _,
      sTensor_one hS]
  orthogonal {a b} hab := by
    rw [mTilde_eq_sTensor, mTilde_eq_sTensor, sTensor_mul hS,
      show (fun p => syn w u (dotF (cd (pi p)) u + a) * syn w u (dotF (cd (pi p)) u + b))
          = fun _ : G × G => (0 : Matrix (n → F) (n → F) ℂ) from
        funext fun p => (isPVM_syn hw u).orthogonal fun h => hab (add_left_cancel h)]
    show (∑ p, smulKron (S p) (0 : Matrix (n → F) (n → F) ℂ)) = 0
    simp only [smulKron_zero_right, Finset.sum_const_zero]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [DecidableEq n] in
/-- The pairing is additive in its right argument too. -/
theorem dotF_add_right (a u v : n → F) : dotF a (u + v) = dotF a u + dotF a v := by
  rw [dotF, dotF, dotF, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    show a l * (u l + v l) = a l * u l + a l * v l
    ring

omit [Fintype F] [DecidableEq F] [DecidableEq n] [Fintype G] [DecidableEq G] in
/-- So is the phase the first tensor factor carries. -/
theorem cdPhase_add (pi : G × G → G) (cd : G → (n → F)) (e : F) (u v : n → F) (p : G × G) :
    cdPhase pi cd e (u + v) p = cdPhase pi cd e u p + cdPhase pi cd e v p := by
  simp only [cdPhase]
  rw [dotF_add_right, mul_add, map_add]

/-- **Linearity in the argument**: `W~^e(u) W~^e(v) = W~^e(u + v)`, exactly. Both tensor factors
are additive --- the sign because the pairing is, the generalized Pauli by the Weyl family's own
group law --- so no error term and no hypothesis beyond projectivity appears. With
`wTilde_mul_wTilde` this is the second of the two Pauli group relations
`lem:qld-exact-paulis` asserts. -/
theorem wTilde_mul_add {S : G × G → R} (hS : IsPVMIn S) (pi : G × G → G)
    (cd : G → (n → F)) {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w) (e : F)
    (u v : n → F) :
    wTilde S pi cd w e u * wTilde S pi cd w e v = wTilde S pi cd w e (u + v) := by
  rw [wTilde_eq, wTilde_eq, wTilde_eq, smulKron_mul, hS.pvmObs_mul, smul_add, hw.map_add]
  congr 1
  refine congrArg (pvmObs S) (funext fun p => ?_)
  simp only [Pi.mul_apply]
  rw [cdPhase_add, sgn_add]

end PVM

/-! ## The point measurement at a point, and the shift -/

section Shift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

omit [Fintype F] [DecidableEq F] in
/-- In characteristic two a sum is its own difference. -/
theorem add_self_eq_zero' (a : F) : a + a = 0 := by
  rw [← two_mul, MIPRE.Weyl.two_eq_zero, zero_mul]

omit [Fintype F] [DecidableEq F] in
/-- The partner of `a` in a fibre of the sum, in characteristic two. -/
theorem add_eq_iff_eq_add (a b c : F) : a + b = c ↔ b = c + a := by
  constructor
  · rintro rfl
    rw [add_comm a b, add_assoc, add_self_eq_zero', add_zero]
  · rintro rfl
    rw [← add_assoc, add_comm a c, add_assoc, add_self_eq_zero', add_zero]

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- The strategy's `(Point, W)` measurement at `u`, read as a field element. -/
def ptAtPOVM (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) :
    POVMIn F R :=
  (P (.point W u)).map rdVal

variable [Algebra ℂ R] [StarModule ℂ R] [StarProper R]

theorem hatPtPOVM_eq_kron (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) :
    hatPtPOVM P W u
      = (kronIn (ptAtPOVM P W u) (synPOVM W u) (isPVM_synPOVM W u)).map fun p => p.1 + p.2 :=
  rfl

/-- **The convolution, summed along the shift.** In characteristic two `c + a` is the partner of
`a` in the fibre of the sum over `c`, so summing the product family along `a` is summing it over
that fibre --- which is the hatted point measurement at `c`. This is the step that turns
`mTilde`'s defining sum into the hatted point measurement the helper's agreement names. -/
theorem sum_kron_syn_eq_hatMats (P : Question F m → POVMIn (Answer F m d) R) (W : Bas)
    (u : Point F m) (c : F) :
    ∑ a : F, smulKron ((ptAtPOVM P W u).op a) ((synPOVM W u).mats (c + a)).val
      = hatMats P W u c := by
  rw [hatMats, hatPtPOVM_eq_kron, POVMIn.map_op, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (c + a) (fun b _ hb => if_neg fun h => hb
      ((add_eq_iff_eq_add a b c).mp h)) fun hmem => absurd (mem_univ (c + a)) hmem,
    if_pos ((add_eq_iff_eq_add a (c + a) c).mpr rfl), kronIn_op]

end Shift

/-! ## The first cut, read on the physical model

The first cut `cut1` of the physical model hands the first player's far half `A''` to the second
player. An operator of the first player of the physical model that is a product on `A''` ---
`compHom (smulKron T Q)`, `T` on `(Ea, A')` and `Q` a matrix of scalars on `A''` --- against an
operator of the second player that does not see the registers is the first cut's `T` against the
register model's `Y ⊗ Q` carried along `ι₁`: the reading lemmas `cut1_πA`, `cut1_πB` of
`MIPRE/Background/QLD/PhysModel.lean`, both readings sharing one state model. This is the model form
of the matrix regrouping `bornProb_regroupVec`. -/

section Reading

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {F : Type*} [Field F] [Fintype F]
  [DecidableEq F] {m d : ℕ}

variable (I F m d) in
/-- **The physical model reads the model's own operators with the registers inert**: `N` embeds in
its physical model, `X ↦ X ⊗ 1` for each player (`BipartiteModel.inertEmb` at the physical state).
The strategy's measurements are read in the physical model along it. -/
abbrev physInert (N : BipartiteModel 𝒞 𝒜 ℬ) (K : ℕ) : N.Embedding (phys I F m d N K) :=
  N.inertEmb (physE I F m d K) norm_physE

variable {N : BipartiteModel 𝒞 𝒜 ℬ} {K : ℕ}

@[simp]
theorem physInert_ΦA (X : 𝒜) :
    (physInert I F m d N K).ΦA X = diagonal fun _ : PhysReg I F m d K => X := rfl

@[simp]
theorem physInert_ΦB (Y : ℬ) :
    (physInert I F m d N K).ΦB Y = diagonal fun _ : PhysReg I F m d K => Y := rfl

/-- The register operators of the second player of the register model, carried to the first cut:
`Y ⊗ Q` acts as `Q` on `A''` and `Y` with the second player's physical registers inert. -/
theorem ι₁_ΦB_smulKron (Y : ℬ) (Q : Matrix I I ℂ) :
    (ι₁ I F m d N K).ΦB (smulKron Y Q)
      = compHom (smulKron ((physInert I F m d N K).ΦB Y) Q) := by
  rw [ι₁_ΦB, physInert_ΦB]
  congr 1
  ext a b p q
  by_cases h : p = q
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- **A Born probability of the physical model, read on the first cut.** The first player's
operator is a product on the moved half `A''`, the second player's does not see the registers:
the reading lemmas `cut1_πA`, `cut1_πB` and `smulKron X Q = (X ⊗ 1)(1 ⊗ Q)`. -/
theorem phys_bornProb_compHom_smulKron
    (T : Matrix (PadAnc F m d K × I) (PadAnc F m d K × I) 𝒜) (Q : Matrix I I ℂ) (Y : ℬ) :
    (phys I F m d N K).bornProb (compHom (smulKron T Q)) ((physInert I F m d N K).ΦB Y)
      = (cut1 I F m d N K).bornProb T ((ι₁ I F m d N K).ΦB (smulKron Y Q)) := by
  rw [ι₁_ΦB_smulKron]
  show (phys I F m d N K).qform _ = (phys I F m d N K).qform _
  rw [cut1_πA, cut1_πB, ← mul_assoc, ← map_mul, ← map_mul, ← smulKron_eq_diagonal_mul]

end Reading

/-! ## Item 1, as a closeness of two measurements -/

section Item

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

omit [Field F] [Algebra (ZMod 2) F] [NeZero m] in
/-- The marginal `sCoarse` of `ExactPauli.lean` is `polyMarg`. -/
theorem sCoarse_eq_polyMarg {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [PartialOrder R]
    [StarOrderedRing R] (S : POVMIn (PolyPair F m d) R) (W : Bas)
    (g : LowIndDegPoly (F := F) (m := m) (d := d)) :
    sCoarse S.op (PolyPair.proj W) g = (polyMarg S W).op g :=
  (POVMIn.map_op _ _ _).symm

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]

namespace SimulPair

section Generic

variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ}

variable (P : SimulPair M S K ι δ)

/-- **The paper's `M~^{W, ind_m(u)}_a`** (`eq:tilde_M`): the simultaneous pair measurement of
`lem:qld-simultaneous` tensored with the ancilla's generalized Pauli at the shifted syndrome, a
matrix over `K`'s first algebra on the register `Anc F m`. -/
def mTildeAt (W : Bas) (u : Point F m) (a : F) : Matrix (Anc F m) (Anc F m) 𝒜' :=
  mTilde P.SA.op (PolyPair.proj W) cubeData (weylOf W) (indVec u) a

/-- It is a projective measurement. -/
theorem isPVM_mTildeAt [StarModule ℂ 𝒜'] (W : Bas) (u : Point F m) :
    IsPVMIn (P.mTildeAt W u) :=
  isPVM_mTilde P.SA_proj (PolyPair.proj W) cubeData (isWeylFamily_weylOf W) (indVec u)

theorem mTildeAt_eq (W : Bas) (u : Point F m) (a : F) :
    P.mTildeAt W u a
      = ∑ g, smulKron ((polyMarg P.SA W).op g)
          ((synPOVM W u).mats (dotF (cubeData g) (indVec u) + a)).val :=
  Finset.sum_congr rfl fun g _ => by rw [sCoarse_eq_polyMarg, synPOVM_mats]

/-! ### The exact half, at the same data

`wTilde` and its three relations are proved in `MIPRE/Background/QLD/ExactPauli.lean` for an
abstract projective pair measurement and Weyl family. Instantiating them at the simultaneous
measurement of a `SimulPair` puts the exact half and the approximate half of
`lem:qld-exact-paulis` on the *same* objects, which is what the lemma asserts. -/

/-- **The paper's `W~^e(u-tilde)`** (`eq:def-tildewj`) at the simultaneous pair measurement. -/
def wTildeAt (W : Bas) (e : F) (v : Anc F m) : Matrix (Anc F m) (Anc F m) 𝒜' :=
  wTilde P.SA.op (PolyPair.proj W) cubeData (weylOf W) e v

/-- It is self-adjoint. -/
theorem wTildeAt_conjTranspose [StarModule ℂ 𝒜'] (W : Bas) (e : F) (v : Anc F m) :
    star (P.wTildeAt W e v) = P.wTildeAt W e v :=
  wTilde_conjTranspose P.SA_proj (isWeylFamily_weylOf W) e v

/-- It squares to the identity, so it is a genuine `+-1`-valued observable. -/
theorem wTildeAt_mul_self (W : Bas) (e : F) (v : Anc F m) :
    P.wTildeAt W e v * P.wTildeAt W e v = 1 :=
  wTilde_mul_self P.SA_proj (isWeylFamily_weylOf W) e v

/-- **Linearity in the argument**, exactly. -/
theorem wTildeAt_mul_add (W : Bas) (e : F) (v v' : Anc F m) :
    P.wTildeAt W e v * P.wTildeAt W e v' = P.wTildeAt W e (v + v') :=
  wTilde_mul_add P.SA_proj _ _ (isWeylFamily_weylOf W) e v v'

/-- **The exact twisted commutation relation**, with the general phase and no case split. -/
theorem wTildeAt_mul_wTildeAt (e e' : F) (v v' : Anc F m) :
    P.wTildeAt .X e v * P.wTildeAt .Z e' v'
      = sgn (Algebra.trace (ZMod 2) F (e * e' * dotF v v'))
        • (P.wTildeAt .Z e' v' * P.wTildeAt .X e v) :=
  wTilde_mul_wTilde P.SA_proj e e' v v'

end Generic

/-! ### On the physical model

For a pair measurement on the first cut of the physical state, `compHom` of `mTildeAt` is an
operator of the physical model's first player, and the strategy's point measurement is read there
with the registers inert. -/

section Physical

variable {hm : m ∣ Fintype.card F} {N : BipartiteModel 𝒞 𝒜 ℬ}
  {S : N.ProjStrat (qldGame (d := d) hm)} {K : ℕ} {δ : ℝ}

/-- **The physical state is a unit vector**: it is the state of the first cut. The matrix
statement was about the regrouped state `mVec`, whose model is the physical model. -/
theorem mVec_unit (P : CutSimul N S K δ) : ‖(phys (Anc F m) F m d N K).ψ‖ = 1 :=
  P.ψ_unit

/-- **`M~^{W, ind_m(u)}` as a measurement of the physical model's first player**: the elements
`compHom (P.mTildeAt W u a)`, the pair measurement on `(Ea, A')` and the Pauli on `A''`. -/
def mTildePOVM (P : CutSimul N S K δ) (W : Bas) (u : Point F m) :
    POVMIn F (Matrix (PhysReg (Anc F m) F m d K) (PhysReg (Anc F m) F m d K) 𝒜) :=
  ((P.isPVM_mTildeAt W u).pushforward compHom_one).toPOVMIn

@[simp]
theorem mTildePOVM_op (P : CutSimul N S K δ) (W : Bas) (u : Point F m) (a : F) :
    (P.mTildePOVM W u).op a = compHom (P.mTildeAt W u a) := rfl

/-- It is projective. -/
theorem isPVM_mTildePOVM (P : CutSimul N S K δ) (W : Bas) (u : Point F m) :
    IsPVMIn (P.mTildePOVM W u).op :=
  (P.isPVM_mTildeAt W u).pushforward compHom_one

/-- **One term of the agreement, across the cut.** -/
theorem bornProb_mTildeAt (P : CutSimul N S K δ) (W : Bas) (u : Point F m) (a : F) :
    (phys (Anc F m) F m d N K).bornProb (compHom (P.mTildeAt W u a))
        ((physInert (Anc F m) F m d N K).ΦB ((ptAtPOVM S.PB W u).op a))
      = ∑ g, (cut1 (Anc F m) F m d N K).bornProb ((polyMarg P.SA W).op g)
          ((ι₁ (Anc F m) F m d N K).ΦB (smulKron ((ptAtPOVM S.PB W u).op a)
            ((synPOVM W u).mats (dotF (cubeData g) (indVec u) + a)).val)) := by
  rw [P.mTildeAt_eq W u a, map_sum, BipartiteModel.bornProb_sum_left]
  exact Finset.sum_congr rfl fun g _ => phys_bornProb_compHom_smulKron _ _ _

/-- **The agreement of `M~^{W,ind_m(u)}` with the strategy's point measurement is the outcome sum
the helper's chain bounds.** -/
theorem sum_bornProb_mTildeAt (P : CutSimul N S K δ) (W : Bas) (u : Point F m) :
    ∑ a : F, (phys (Anc F m) F m d N K).bornProb (compHom (P.mTildeAt W u a))
        ((physInert (Anc F m) F m d N K).ΦB ((ptAtPOVM S.PB W u).op a))
      = ∑ g, (cut1 (Anc F m) F m d N K).bornProb ((polyMarg P.SA W).op g)
          ((ι₁ (Anc F m) F m d N K).ΦB (hatMats S.PB W u (dotF (cubeData g) (indVec u)))) := by
  rw [Finset.sum_congr rfl fun a (_ : a ∈ univ) => P.bornProb_mTildeAt W u a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_kron_syn_eq_hatMats S.PB W u (dotF (cubeData g) (indVec u)), map_sum,
    BipartiteModel.bornProb_sum_right]

/-- **Item 1 of `lem:qld-exact-paulis`**: the measurement `M~^{W,ind_m(u)}` agrees with the
strategy's `(Point, W)` measurement with probability at least `1 - delta_qld`, on average over a
uniform point, where
`delta_qld = delta_S + 2 (delta_S + sqrt(688 eps) + md/q)`. -/
theorem sum_bornProb_mTilde_ge (P : CutSimul N S K δ) {ε : ℝ} (hfail : 1 - S.value ≤ ε)
    (hd : 1 ≤ d) (W : Bas) :
    1 - (δ + 2 * ((δ + Real.sqrt (688 * ε)) + (m : ℝ) * d / Fintype.card F))
      ≤ ∑ u, uniform (Point F m) u * ∑ a : F,
          (phys (Anc F m) F m d N K).bornProb (compHom (P.mTildeAt W u a))
            ((physInert (Anc F m) F m d N K).ΦB ((ptAtPOVM S.PB W u).op a)) := by
  have h := P.sum_bornProb_cubeData_ge hfail hd W
  have hrw : ∀ u : Point F m,
      uniform (Point F m) u * ∑ g, (cut1 (Anc F m) F m d N K).bornProb ((polyMarg P.SA W).op g)
          ((ι₁ (Anc F m) F m d N K).ΦB (hatMats S.PB W u (dotF (cubeData g) (indVec u))))
        = uniform (Point F m) u * ∑ a : F,
          (phys (Anc F m) F m d N K).bornProb (compHom (P.mTildeAt W u a))
            ((physInert (Anc F m) F m d N K).ΦB ((ptAtPOVM S.PB W u).op a)) :=
    fun u => by rw [P.sum_bornProb_mTildeAt W u]
  rwa [Finset.sum_congr rfl fun u (_ : u ∈ univ) => hrw u] at h

/-- **Item 1 of `lem:qld-exact-paulis` as the paper states it**: on average over a uniform point,
the measurement `M~^{W, ind_m(u)}` and the strategy's `(Point, W)` measurement are consistent to
within `delta_S + 2 (delta_S + sqrt(688 eps) + md/q)`, on the physical state. -/
theorem inconsistency_mTilde_le (P : CutSimul N S K δ) {ε : ℝ} (hfail : 1 - S.value ≤ ε)
    (hd : 1 ≤ d) (W : Bas) :
    (phys (Anc F m) F m d N K).inconsistency (uniform (Point F m)) (fun u => P.mTildePOVM W u)
        (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
          (physInert (Anc F m) F m d N K).ΦB_one)
      ≤ δ + 2 * ((δ + Real.sqrt (688 * ε)) + (m : ℝ) * d / Fintype.card F) := by
  have hd0 := sum_bornProb_diag_eq (sum_uniform_eq_one (Point F m)) P.mVec_unit
    (fun u => P.mTildePOVM W u)
    (fun u => (ptAtPOVM S.PB W u).pushforward (physInert (Anc F m) F m d N K).ΦB
      (physInert (Anc F m) F m d N K).ΦB_one)
  have hge := P.sum_bornProb_mTilde_ge hfail hd W
  simp only [mTildePOVM_op, POVMIn.pushforward_op] at hd0
  linarith

end Physical

end SimulPair

end Item

end MIPRE.QLD


end

end


