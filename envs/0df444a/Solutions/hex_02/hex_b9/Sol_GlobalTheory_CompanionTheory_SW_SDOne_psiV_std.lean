-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SDOne.psiV_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:37.779101+00:00
-- url     : https://prove2.me/submissions/87f20cd8-585d-419d-b5bf-e52c56b06e33

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_15.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalFieldSelfdualMeasureExistsStatement
import Definitions.hex_b1.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormulaStatement
import Definitions.hex_6f.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasureDiscriminantScaledStatement
import Definitions.hex_a4.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfDualStandardMeasures
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SDOne
open GroundTheory.Global GroundTheory.LocalField
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.SDOne
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) :
    psiV F (Circle.coeHom.compAddChar (adelicChar F)) v y = ((localAdelicChar F v y : Circle) : ℂ) := by
  classical
  show ((adelicChar F (pairA F 0 (singleV F v y)) : Circle) : ℂ) = ((adelicChar F (finitePlaceIncl v y) : Circle) : ℂ)
  congr 2
end GlobalTheory.CompanionTheory.SW.SDOne
