-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormSB.continuous_norm_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:58.453821+00:00
-- url     : https://prove2.me/submissions/f7b9ba0e-fc88-4950-900d-0b9a410536fb

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormSB
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.NormSB
theorem _root_.solution : Continuous (fun x : E => Algebra.norm F x) := by
  haveI := GroundTheory.LocalField.isModuleTopology F E
  obtain ⟨c, hc⟩ := Algebra.trace_surjective F E 1
  have e : (fun x : E => Algebra.norm F x) =
      fun x => Algebra.trace F E (c * (x * conj F E x)) := by
    funext x
    rw [← algebraMap_norm_eq_mul_conj, mul_comm c, ← Algebra.smul_def, map_smul, hc, smul_eq_mul,
      mul_one]
  rw [e]
  exact (IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)).comp
    (continuous_const.mul (continuous_id.mul continuous_conj))
end GlobalTheory.CompanionTheory.NormSB
