-- Prove2me | solution 2 for PositivityTheory.ThK.PT.secOf_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:48:48.03332+00:00
-- url     : https://prove2.me/submissions/f966bc2b-4436-4528-9905-6596e6123050

import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open PositivityTheory.ThK.PT
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
attribute [local instance] PositivityTheory.ThK.PT.locField
attribute [local instance] PositivityTheory.ThK.PT.charZeroFv
attribute [local instance] PositivityTheory.ThK.PT.invTwoFv
attribute [local instance] PositivityTheory.ThK.PT.modTopEv
namespace PositivityTheory.ThK.PT
theorem _root_.solution {G S : Type} [Group G] [AddCommGroup S] [Module ℂ S] (om : G →* Module.End ℂ S) (l : S →ₗ[ℂ] ℂ) (h : G) (φ : S) :
    secOf om l (om h φ) = fun g => secOf om l φ (g * h) := funext fun g => by
  change l (om g (om h φ)) = l (om (g * h) φ)
  rw [map_mul, Module.End.mul_apply]
end PositivityTheory.ThK.PT
