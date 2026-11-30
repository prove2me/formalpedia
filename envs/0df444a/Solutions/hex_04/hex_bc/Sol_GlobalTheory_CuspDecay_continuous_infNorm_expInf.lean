-- Prove2me | solution 1 for GlobalTheory.CuspDecay.continuous_infNorm_expInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:44:39.333144+00:00
-- url     : https://prove2.me/submissions/0e137114-c047-4911-9c4e-d0dde6d19408

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
import Theorems.hex_57.hex_09.Thm_GlobalTheory_SmoothForms_exp_algInf
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_SmoothForms_isExpFam_expInf
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
open GlobalTheory.SmoothForms
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.CuspDecay
theorem _root_.solution (R : RealPoints θ V) (X : LieInf V) (τ : D.what₂.Tau) :
    Continuous fun t : ℝ => infNorm θ V τ (expInf θ V (t • X : LieInf V)) := by
  have h1 : Continuous fun t : ℝ => NormedSpace.exp (t • (X τ).1) := by
    have : CompleteSpace (AlgInf V) := FiniteDimensional.complete ℝ _
    letI : NormedAlgebra ℚ (AlgInf V) := NormedAlgebra.restrictScalars ℚ ℝ _
    have h0 : Continuous fun t : ℝ => (NormedSpace.exp (t • jInf V X) : AlgInf V) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have h3 : Continuous fun u : AlgInf V => u τ := continuous_apply τ
    exact (h3.comp h0).congr fun t => exp_algInf V _ τ
  have h2 : Continuous (Matrix.toEuclideanCLM (n := Fin V.rank) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin V.rank) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  refine (h2.comp h1).nnnorm.congr fun t => ?_
  rw [infNorm, (isExpFam_expInf R _).2]
  rfl
end GlobalTheory.CuspDecay
