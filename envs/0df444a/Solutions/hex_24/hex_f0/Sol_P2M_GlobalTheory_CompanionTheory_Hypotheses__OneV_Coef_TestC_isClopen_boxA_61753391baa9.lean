-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isClopen_boxA_61753391baa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:59.025151+00:00
-- url     : https://prove2.me/submissions/7f9e8085-4d24-4587-86a2-44bb40082345

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_f5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestTContinuousHasCompactSupport
import Theorems.hex_03.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isOpen_boxA_324e3cda81ac
import Theorems.hex_5f.hex_48.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isCompact_boxA_a045c498eb02
import Theorems.hex_b4.hex_c3.Thm_GlobalTheory_HCChar_IsCartanSub_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.TestC
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.TestC
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) (hU : ∀ v, IsCompact (U v) ∧ IsOpen (U v)) :
    IsClopen (GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.boxA S U) :=
  ⟨(isCompact_boxA S U fun v => (hU v).1).isClosed, isOpen_boxA S U fun v => (hU v).2⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.TestC
