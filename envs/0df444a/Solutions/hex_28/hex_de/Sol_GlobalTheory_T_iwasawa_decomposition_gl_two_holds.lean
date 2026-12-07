-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_decomposition_gl_two_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:09.896771+00:00
-- url     : https://prove2.me/submissions/d82682fc-6e88-4d0a-a57b-bef57225c133

import Mathlib
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHoldsStatement
import Theorems.hex_75.hex_40.Thm_GlobalTheory_CompanionTheory_GIntIw_iwasawa_decomposition_gl_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (g : GL (Fin 2) F), ∃ (x : F) (m n : ℤ), ∃ κ ∈ GLnLocal.integralGL F 2, g = Ad3.uni2 x * Ad3.dg2 (unifUnit F ^ m) (unifUnit F ^ n) * κ := by
  first | exact @GlobalTheory.CompanionTheory.GIntIw.iwasawa_decomposition_gl_two | exact GlobalTheory.CompanionTheory.GIntIw.iwasawa_decomposition_gl_two | (intros; apply GlobalTheory.CompanionTheory.GIntIw.iwasawa_decomposition_gl_two <;> assumption)
end _root_.GlobalTheory.T
