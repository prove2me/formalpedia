-- Prove2me | solution 1 for PositivityTheory.KCo.conjQ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:17.889003+00:00
-- url     : https://prove2.me/submissions/abb3a0d2-5b31-44d5-a3b5-156c1939b291

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.KCo
theorem _root_.solution (h : IsCMExt F E σ) (x : E) : conjQ h x = σ x := rfl
end PositivityTheory.KCo
