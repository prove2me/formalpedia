-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.mn_Ds_IT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:41:43.373816+00:00
-- url     : https://prove2.me/submissions/77999042-6aa8-4066-ab9e-176eede4be1e

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_8b.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_Dtop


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
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (s : Fin n') : bc_IT X.Fr (X.Ds s) := by
  have hr : 1 ≤ r := by have := X.hH.2.1; omega
  exact bc_IT_Dtop X.S.w X.Fr X.hV X.hH.2.2.2.2 hr X.hH.2.2.1 X.hg _
end Formalism.MainNotions.G.symbolGeneratorData
