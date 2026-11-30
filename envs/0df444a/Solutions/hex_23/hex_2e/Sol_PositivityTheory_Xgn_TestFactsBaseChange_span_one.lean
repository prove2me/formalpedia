-- Prove2me | solution 1 for PositivityTheory.Xgn.TestFactsBaseChange.span_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:56.202607+00:00
-- url     : https://prove2.me/submissions/10da8f41-6258-4f8d-956c-7635979cf5e9

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_8c.hex_97.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestFactsBaseChange
import Theorems.hex_ad.hex_61.Thm_PositivityTheory_Xgn_TestFactsBaseChange_span_span
import Theorems.hex_3b.hex_ee.Thm_PositivityTheory_Xgn_TestFactsBaseChange_bcMap_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestFactsBaseChange
namespace PositivityTheory.Xgn.TestFactsBaseChange
theorem _root_.solution {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C]
    [Algebra Ω C] (R₁ : Subalgebra o Ω) (RC : Subalgebra o C)
    (h : ∀ a ∈ R₁, algebraMap Ω C a ∈ RC) (ι : Type) (S : Set (ι → Ω)) :
    spanOver RC (bcMap Ω C ι '' (spanOver R₁ (bcMap Ω Ω ι '' S) : Set (ι → Ω))) =
      spanOver RC (bcMap Ω C ι '' S) :=
  span_span R₁ RC h _ (map_add _) (bcMap_smul ι) _ (fun _ => rfl) S
end PositivityTheory.Xgn.TestFactsBaseChange
