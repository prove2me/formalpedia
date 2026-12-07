-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinQ.adelic_GL2_ext_of_local_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:44.346484+00:00
-- url     : https://prove2.me/submissions/f147c680-4a99-4430-93d7-e8849b67bace

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Theorems.hex_5b.hex_a5.Thm_GroundTheory_Automorphic_Reduction_adelicGL_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinQ
namespace GlobalTheory.CompanionTheory.RankinQ
theorem _root_.solution (g g' : G2) (h : ∀ v, finAt v g = finAt v g') (h' : ∀ w, infAt w g = infAt w g') : g = g' :=
  GroundTheory.Automorphic.Reduction.adelicGL_ext h' h
end GlobalTheory.CompanionTheory.RankinQ
