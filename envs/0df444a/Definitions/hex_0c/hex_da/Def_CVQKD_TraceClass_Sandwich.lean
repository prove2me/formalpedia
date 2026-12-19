-- Prove2me | Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
-- name    : CVQKD_TraceClass_Sandwich
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:45.16761+00:00
-- url     : https://prove2.me/theorems/0cda9966-7648-5370-8758-d55c62a6f7cd
-- title:
--   CVQKD definitions for TraceClass / Sandwich
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Sandwich` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `crossMap`, `crossMap_val`, `cross_mem`, `cross_polarization`, `positiveTrace_sandwich_le`, `sandwich`, `sandwich_diagonal`, `sandwich_mem`, `sandwich_positive` (9 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Sandwich` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Sandwich.lean#L11-L90

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def sandwich (A : H →L[ℂ] G) (T : H →L[ℂ] H) : G →L[ℂ] G := A ∘L T ∘L A.adjoint

theorem sandwich_positive (A : H →L[ℂ] G) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    (sandwich A T).IsPositive := hT.conj_adjoint A

theorem sandwich_diagonal (A : H →L[ℂ] G) {T : H →L[ℂ] H} (hT : T.IsPositive) (v : G) :
    (inner ℂ v (sandwich A T v)).re = ‖(A ∘L CFC.sqrt T).adjoint v‖ ^ 2 := by
  change (inner ℂ v (A (T (A.adjoint v)))).re = _
  rw [← adjoint_inner_left A, positive_sqrt_diagonal hT, adjoint_comp,
    positive_sqrt_adjoint hT, comp_apply]

/-- The usual two-sided ideal bound, proved for arbitrary complete Hilbert
spaces with the existing extended positive trace. -/
theorem positiveTrace_sandwich_le (A : H →L[ℂ] G) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    positiveOperatorTrace (sandwich A T) ≤ ENNReal.ofReal (‖A‖ ^ 2) * positiveOperatorTrace T := by
  let b := chosenBasis H
  apply positiveOperatorTrace_le
  intro m v hv
  simp_rw [sandwich_diagonal A hT]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (‖(A ∘L CFC.sqrt T) (b i)‖ ^ 2) :=
      finite_frame_adjoint_energy_le b _ v hv
    _ ≤ ∑' i, ENNReal.ofReal (‖A‖ ^ 2 * ‖CFC.sqrt T (b i)‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      have h := A.le_opNorm (CFC.sqrt T (b i))
      dsimp only [comp_apply]
      nlinarith [norm_nonneg (A (CFC.sqrt T (b i))), norm_nonneg A,
        norm_nonneg (CFC.sqrt T (b i))]
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖A‖)]
      rw [ENNReal.tsum_mul_left, positiveOperatorTrace_eq_basis b hT]
      simp_rw [positive_sqrt_diagonal hT]

theorem sandwich_mem (A : H →L[ℂ] G) {T : H →L[ℂ] H} (hT : T ∈ operators H) :
    sandwich A T ∈ operators G := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    apply Submodule.subset_span
    refine ⟨sandwich_positive A hT.1, ?_⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2)
      (positiveTrace_sandwich_le A hT.1)
  | zero => simp [sandwich]
  | add T S _ _ ihT ihS =>
    simpa [sandwich, comp_add, add_comp] using (operators G).add_mem ihT ihS
  | smul c T _ ih =>
    simpa [sandwich, comp_smul, smul_comp] using (operators G).smul_mem c ih

/-- Complex polarization in the two bounded maps; no adjoint or positivity
assumption on the middle operator is needed. -/
theorem cross_polarization (A B : H →L[ℂ] G) (T : H →L[ℂ] H) :
    A ∘L T ∘L B.adjoint = (1 / 4 : ℂ) •
      (sandwich (A + B) T - sandwich (A - B) T +
        Complex.I • sandwich (A + Complex.I • B) T -
        Complex.I • sandwich (A - Complex.I • B) T) := by
  have hi : (Complex.I • B).adjoint = (-Complex.I) • B.adjoint := by
    rw [map_smulₛₗ]
    simp
  simp only [sandwich, map_add, map_sub, hi]
  ext x
  simp only [comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem cross_mem (A B : H →L[ℂ] G) {T : H →L[ℂ] H} (hT : T ∈ operators H) :
    A ∘L T ∘L B.adjoint ∈ operators G := by
  rw [cross_polarization]
  exact (operators G).smul_mem _ ((operators G).sub_mem
    ((operators G).add_mem ((operators G).sub_mem (sandwich_mem _ hT) (sandwich_mem _ hT))
      ((operators G).smul_mem _ (sandwich_mem _ hT)))
    ((operators G).smul_mem _ (sandwich_mem _ hT)))

/-- Bounded cross-sandwiches on the concrete trace-class vector spaces. -/
def crossMap (A B : H →L[ℂ] G) : TC H →ₗ[ℂ] TC G where
  toFun T := ⟨A ∘L T.val ∘L B.adjoint, cross_mem A B T.property⟩
  map_add' T S := Subtype.ext (by simp [comp_add, add_comp])
  map_smul' c T := Subtype.ext (by simp [smul_comp])

@[simp] theorem crossMap_val (A B : H →L[ℂ] G) (T : TC H) :
    (crossMap A B T).val = A ∘L T.val ∘L B.adjoint := rfl

end CVQKD.TraceClass


