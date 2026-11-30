-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_DlO_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:40:49.738222+00:00
-- url     : https://prove2.me/submissions/e205aa33-d955-4fb6-b3dd-025241905585

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Theorems.hex_3f.hex_e3.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_DlM_mem
import Theorems.hex_d4.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_det_mem_subalgebra_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (j : ℤ) : X.DlO j ∈ X.SS := det_mem_subalgebra_alt _ _ (ph_DlM_mem X j)
end Formalism.MainNotions.G.symbolGeneratorData
