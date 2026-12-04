-- Prove2me | solution 1 for GlobalTheory.SobLoc.oneP_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:00.681624+00:00
-- url     : https://prove2.me/submissions/105b6ce7-9d11-420f-93f8-bed0fe1afc55

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_SobLoc_exp_mem
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_PointAtPlaceHom_atTau_mul
import Theorems.hex_69.hex_2e.Thm_GlobalTheory_PointAtPlaceHom_atTau_one
import Theorems.hex_5c.hex_3e.Thm_GlobalTheory_PointAtPlaceHom_continuousOn_atTau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
open scoped Classical
variable {D : D7}
namespace GlobalTheory.SobLoc
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) {τ : D.what₂.Tau} (hd : (gramAt D V τ).det ≠ 0)
    {X : Mt V.rank} (hX : X ∈ lieAt V τ) :
    Continuous (oneP θ V τ X) ∧ oneP θ V τ X 0 = 1 ∧ ∀ a b, oneP θ V τ X (a + b) = oneP θ V τ X a * oneP θ V τ X b := by
  refine ⟨?_, ?_, fun a b => ?_⟩
  · have h : Continuous fun t : ℝ => NormedSpace.exp (t • X) := by
      open scoped Matrix.Norms.Operator in
      exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
    exact (GlobalTheory.PointAtPlaceHom.continuousOn_atTau hθ V τ).comp_continuous h fun t => exp_mem hd hX t
  · rw [oneP, zero_smul, NormedSpace.exp_zero, GlobalTheory.PointAtPlaceHom.atTau_one hθ]
  · rw [oneP, add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left a).smul_right b),
      GlobalTheory.PointAtPlaceHom.atTau_mul hθ V τ (exp_mem hd hX a) (exp_mem hd hX b)]
    rfl
end GlobalTheory.SobLoc
