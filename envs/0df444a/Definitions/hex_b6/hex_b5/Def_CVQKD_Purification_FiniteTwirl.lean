-- Prove2me | Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
-- name    : CVQKD_Purification_FiniteTwirl
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:41.222146+00:00
-- url     : https://prove2.me/theorems/b6b52dab-6fd0-5fb6-9694-5390ff1f5e8a
-- title:
--   CVQKD definitions for Purification / FiniteTwirl
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.FiniteTwirl` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_unitaryConjugation`, `haarTwirl`, `haarTwirl_apply`, `haarTwirl_trace`, `haarTwirl_uniform_finite`, `integrable_unitaryConjugation`, `unitaryConjugation`, `unitaryConjugation_apply`, `unitaryConjugation_mul`, `unitaryConjugation_trace` (10 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.FiniteTwirl` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FiniteTwirl.lean#L14-L100

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
namespace CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Conjugation as a point in the finite-dimensional space of linear channels. -/
def unitaryConjugation (V : Matrix.unitaryGroup I ℂ) :
    Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
  ((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).flip V.valᴴ).comp
    (ContinuousLinearMap.mul ℂ (Matrix I I ℂ) V.val)

@[simp] theorem unitaryConjugation_apply (V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) :
    unitaryConjugation V M = V.val * M * V.valᴴ := rfl

theorem continuous_unitaryConjugation : Continuous (unitaryConjugation (I := I)) := by
  exact (((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).flip.continuous).comp
    continuous_subtype_val.star).clm_comp
      ((ContinuousLinearMap.mul ℂ (Matrix I I ℂ)).continuous.comp continuous_subtype_val)

theorem unitaryConjugation_trace (V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) :
    (unitaryConjugation V M).trace = M.trace := by
  have hV : V.valᴴ * V.val = 1 := V.property.1
  rw [unitaryConjugation_apply, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)

/-- The Haar twirl; the general measure parameter is specialized to the full
unitary-group probability Haar measure in the physical construction. -/
def haarTwirl : Matrix I I ℂ →L[ℂ] Matrix I I ℂ :=
  ∫ U, unitaryConjugation (W U) ∂μ

theorem integrable_unitaryConjugation (hW : Continuous W) :
    Integrable (fun U => unitaryConjugation (W U)) μ := by
  convert! Continuous.integrable_of_hasCompactSupport (μ := μ)
    (f := fun U : G => unitaryConjugation (W U))
    (by convert! continuous_unitaryConjugation.comp hW using 1)
    (HasCompactSupport.of_compactSpace _) using 1

theorem haarTwirl_apply (hW : Continuous W) (M : Matrix I I ℂ) :
    haarTwirl μ W M = ∫ U, (W U).val * M * (W U).valᴴ ∂μ :=
  ContinuousLinearMap.integral_apply (integrable_unitaryConjugation μ W hW) M

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_uniform_finite (hW : Continuous W) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (U : Fin m → G) (p : Fin m → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ M : Matrix I I ℂ,
        haarTwirl μ W M = ∑ j, p j • ((W (U j)).val * M * (W (U j)).valᴴ) := by
  obtain ⟨m, hm, U, p, hp, hp1, heq⟩ :=
    continuous_integral_eq_finite_average μ (fun U => unitaryConjugation (W U))
      (by convert! continuous_unitaryConjugation.comp hW using 1)
  refine ⟨m, hm, U, p, hp, hp1, fun M => ?_⟩
  change (∫ U, unitaryConjugation (W U) ∂μ) M = _
  rw [heq]
  simp only [_root_.sum_apply, _root_.smul_apply,
    unitaryConjugation_apply]

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem haarTwirl_trace (hW : Continuous W) (M : Matrix I I ℂ) :
    (haarTwirl μ W M).trace = M.trace := by
  obtain ⟨m, _, U, p, _, hp1, heq⟩ := haarTwirl_uniform_finite μ W hW
  rw [heq M, Matrix.trace_sum]
  simp only [Matrix.trace_smul, ← unitaryConjugation_apply, unitaryConjugation_trace,
    ← Finset.sum_smul, hp1, one_smul]

theorem unitaryConjugation_mul (V V' : Matrix.unitaryGroup I ℂ) :
    unitaryConjugation (V * V') = (unitaryConjugation V).comp (unitaryConjugation V') := by
  ext M : 1
  change (V.val * V'.val) * M * (V.val * V'.val)ᴴ = V.val * (V'.val * M * V'.valᴴ) * V.valᴴ
  rw [Matrix.conjTranspose_mul]
  noncomm_ring

end CVQKD.Purification


