-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC.isSB_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:41.698796+00:00
-- url     : https://prove2.me/submissions/0651a28b-3888-4a3f-8e59-c5de5731bf1c

import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
import Definitions.hex_c8.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_CmbVCrdV
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix HeckeCharacterZeroLocus.SiegelWeilU
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
open PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (bs : Module.Basis (Fin 2) F E) {m n : ℕ} (u : GL (Fin n) (HeckeCharacterZeroLocus.SiegelWeilU.AF F ⊗[F] E))
  (v : HeightOneSpectrum (𝓞 F))
namespace PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
theorem _root_.solution (φ : (Fin m × Fin n × Fin 2 → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v) → ℂ)
    (hφ : IsLocallyConstant φ ∧ HasCompactSupport φ) :
    HeckeCharacterZeroLocus.SiegelWeilU.IsSB (fun Y : Fin n → Fin m → HeckeCharacterZeroLocus.SiegelWeilU.Fv F v ⊗[F] E => φ (crdV bs v (toMxV v Y * Av u v))) :=
  ⟨hφ.1.comp_continuous (eH bs u v).continuous, hφ.2.comp_homeomorph (eH bs u v)⟩
end PositivityTheory.SiegelWeilFormula.ThetaDictR.PureC
