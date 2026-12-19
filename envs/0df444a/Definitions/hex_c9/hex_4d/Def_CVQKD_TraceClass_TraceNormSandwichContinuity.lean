-- Prove2me | Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
-- name    : CVQKD_TraceClass_TraceNormSandwichContinuity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:13.705204+00:00
-- url     : https://prove2.me/theorems/c94dc40c-cb3f-54e1-844e-31cbb9dbe384
-- title:
--   CVQKD definitions for TraceClass / TraceNormSandwichContinuity
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormSandwichContinuity` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Continuity of operator sandwiches in the actual Hermitian trace norm. Real polarization and the proved sandwich trace-norm bound produce a bounded bilinear map; no continuity in the weaker ambient operator norm is substituted. Specifically, it provides `continuous_sandwichMap`, `symmetricCross`, `symmetricCrossBilin`, `symmetricCrossBilin_apply`, `symmetricCrossCLM`, `symmetricCrossCLM_apply`, `symmetricCrossMap`, `symmetricCrossMapCLM`, `symmetricCrossMapCLM_apply`, `symmetricCrossMapCLM_norm_le`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormSandwichContinuity` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormSandwichContinuity.lean#L16-L173

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Continuity of operator sandwiches in the actual Hermitian trace norm.
Real polarization and the proved sandwich trace-norm bound produce a bounded
bilinear map; no continuity in the weaker ambient operator norm is substituted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap NormedSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The Hermitian mixed term of real polarization. -/
def symmetricCross (T : HermitianTC H) (A B : H →L[ℂ] G) : HermitianTC G :=
  (1 / 2 : ℝ) • (sandwichMap (A + B) T - sandwichMap (A - B) T)

theorem symmetricCross_operator (T : HermitianTC H) (A B : H →L[ℂ] G) :
    operator (symmetricCross T A B) =
      A ∘L operator T ∘L B.adjoint + B ∘L operator T ∘L A.adjoint := by
  simp only [symmetricCross, map_smul, map_sub, sandwichMap_operator, sandwich,
    map_add, add_comp, sub_comp, comp_add, comp_sub]
  module

 theorem adjoint_real_smul (c : ℝ) (A : H →L[ℂ] G) :
    (c • A).adjoint = c • A.adjoint := by
  change ((c : ℂ) • A).adjoint = (c : ℂ) • A.adjoint
  rw [map_smulₛₗ]
  simp

/-- Real-bilinear mixed sandwiches, valued in the genuine trace-class type. -/
def symmetricCrossBilin (T : HermitianTC H) :
    (H →L[ℂ] G) →ₗ[ℝ] (H →L[ℂ] G) →ₗ[ℝ] HermitianTC G :=
  LinearMap.mk₂ ℝ (symmetricCross T)
    (by
      intro A B C
      apply operator_injective
      simp only [symmetricCross_operator, map_add, add_comp, comp_add]
      abel)
    (by
      intro c A B
      apply operator_injective
      simp only [symmetricCross_operator, map_smul, adjoint_real_smul, smul_comp,
        comp_smul, smul_add])
    (by
      intro A B C
      apply operator_injective
      simp only [symmetricCross_operator, map_add, add_comp, comp_add]
      abel)
    (by
      intro c A B
      apply operator_injective
      simp only [symmetricCross_operator, map_smul, adjoint_real_smul, smul_comp,
        comp_smul, smul_add])

@[simp] theorem symmetricCrossBilin_apply (T : HermitianTC H) (A B : H →L[ℂ] G) :
    symmetricCrossBilin T A B = symmetricCross T A B := rfl

theorem symmetricCross_norm_le_square (T : HermitianTC H) (A B : H →L[ℂ] G) :
    ‖symmetricCross T A B‖ ≤ (‖A‖ + ‖B‖) ^ 2 * ‖T‖ := by
  have hp : ‖A + B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    nlinarith [norm_add_le A B, norm_nonneg (A + B), norm_nonneg A, norm_nonneg B]
  have hm : ‖A - B‖ ^ 2 ≤ (‖A‖ + ‖B‖) ^ 2 := by
    nlinarith [norm_sub_le A B, norm_nonneg (A - B), norm_nonneg A, norm_nonneg B]
  have hsum := add_le_add (sandwichMap_norm_le (A + B) T) (sandwichMap_norm_le (A - B) T)
  have hsub := norm_sub_le (sandwichMap (A + B) T) (sandwichMap (A - B) T)
  rw [symmetricCross, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg T),
    mul_le_mul_of_nonneg_right hm (norm_nonneg T)]

/-- A product bound follows by normalizing the two independent inputs. -/
theorem symmetricCross_norm_le (T : HermitianTC H) (A B : H →L[ℂ] G) :
    ‖symmetricCross T A B‖ ≤ (4 * ‖T‖) * ‖A‖ * ‖B‖ := by
  let F := symmetricCrossBilin (G := G) T
  change ‖F A B‖ ≤ _
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  have hunit := symmetricCross_norm_le_square T (NormedSpace.normalize A) (NormedSpace.normalize B)
  rw [norm_normalize hA, norm_normalize hB] at hunit
  have heq : F A B = ‖A‖ • ‖B‖ • F (NormedSpace.normalize A) (NormedSpace.normalize B) := by
    conv_lhs => rw [← norm_smul_normalize A, ← norm_smul_normalize B]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_comm _ _ _
  rw [heq, norm_smul, norm_smul, norm_norm, norm_norm]
  have h := mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  dsimp [F] at *
  nlinarith

def symmetricCrossCLM (T : HermitianTC H) :
    (H →L[ℂ] G) →L[ℝ] (H →L[ℂ] G) →L[ℝ] HermitianTC G :=
  (symmetricCrossBilin T).mkContinuous₂ (4 * ‖T‖) (symmetricCross_norm_le T)

@[simp] theorem symmetricCrossCLM_apply (T : HermitianTC H) (A B : H →L[ℂ] G) :
    symmetricCrossCLM T A B = symmetricCross T A B := rfl

theorem symmetricCross_self (T : HermitianTC H) (A : H →L[ℂ] G) :
    symmetricCross T A A = (2 : ℝ) • sandwichMap A T := by
  apply operator_injective
  rw [symmetricCross_operator, map_smul, sandwichMap_operator, sandwich, two_smul]

/-- Fixed-input sandwiches are continuous in the actual output trace norm. -/
theorem continuous_sandwichMap (T : HermitianTC H) :
    Continuous (fun A : H →L[ℂ] G => sandwichMap A T) := by
  have h : (fun A : H →L[ℂ] G => sandwichMap A T) =
      fun A => (1 / 2 : ℝ) • symmetricCrossCLM T A A := by
    funext A
    rw [symmetricCrossCLM_apply, symmetricCross_self, smul_smul]
    norm_num
  rw [h]
  exact ((symmetricCrossCLM (G := G) T).continuous.clm_apply continuous_id).const_smul (1 / 2 : ℝ)

/-- The same mixed term, linear in the trace-class input. -/
def symmetricCrossMap (A B : H →L[ℂ] G) : HermitianTC H →ₗ[ℝ] HermitianTC G :=
  (1 / 2 : ℝ) • (sandwichMap (A + B) - sandwichMap (A - B))

@[simp] theorem symmetricCrossMap_apply (A B : H →L[ℂ] G) (T : HermitianTC H) :
    symmetricCrossMap A B T = symmetricCross T A B := rfl

def symmetricCrossMapCLM (A B : H →L[ℂ] G) : HermitianTC H →L[ℝ] HermitianTC G :=
  (symmetricCrossMap A B).mkContinuous (4 * ‖A‖ * ‖B‖) (by
    intro T
    simpa only [symmetricCrossMap_apply, mul_assoc, mul_left_comm, mul_comm] using
      symmetricCross_norm_le T A B)

@[simp] theorem symmetricCrossMapCLM_apply (A B : H →L[ℂ] G) (T : HermitianTC H) :
    symmetricCrossMapCLM A B T = symmetricCross T A B := rfl

theorem symmetricCrossMapCLM_norm_le (A B : H →L[ℂ] G) :
    ‖symmetricCrossMapCLM A B‖ ≤ 4 * ‖A‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro T
  simpa only [symmetricCrossMapCLM_apply, mul_assoc, mul_left_comm, mul_comm] using
    symmetricCross_norm_le T A B

/-- Polarization is bilinear even with the output norm being the operator
norm between the two actual trace-class normed spaces. -/
def symmetricCrossOperatorBilin :
    (H →L[ℂ] G) →ₗ[ℝ] (H →L[ℂ] G) →ₗ[ℝ] (HermitianTC H →L[ℝ] HermitianTC G) :=
  LinearMap.mk₂ ℝ symmetricCrossMapCLM
    (by
      intro A B C
      ext T
      change symmetricCrossBilin T (A + B) C = symmetricCrossBilin T A C + symmetricCrossBilin T B C
      simp only [map_add, LinearMap.add_apply])
    (by
      intro c A B
      ext T
      change symmetricCrossBilin T (c • A) B = c • symmetricCrossBilin T A B
      simp only [map_smul, LinearMap.smul_apply])
    (by
      intro A B C
      ext T
      change symmetricCrossBilin T A (B + C) = symmetricCrossBilin T A B + symmetricCrossBilin T A C
      exact (symmetricCrossBilin T A).map_add B C)
    (by
      intro c A B
      ext T
      change symmetricCrossBilin T A (c • B) = c • symmetricCrossBilin T A B
      exact (symmetricCrossBilin T A).map_smul c B)

set_option maxHeartbeats 800000 in
def symmetricCrossOperatorCLM :
    (H →L[ℂ] G) →L[ℝ] (H →L[ℂ] G) →L[ℝ] (HermitianTC H →L[ℝ] HermitianTC G) :=
  (symmetricCrossOperatorBilin (H := H) (G := G)).mkContinuous₂ 4 (by
    intro A B
    exact symmetricCrossMapCLM_norm_le A B)

@[simp] theorem symmetricCrossOperatorCLM_apply (A B : H →L[ℂ] G) (T : HermitianTC H) :
    symmetricCrossOperatorCLM A B T = symmetricCross T A B := rfl

end CVQKD.TraceClass.HermitianTC


