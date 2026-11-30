-- Prove2me | solution 1 for PositivityTheory.Xgn.TestFactsBaseChange.span_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:58.475106+00:00
-- url     : https://prove2.me/submissions/da280bf2-b1e4-430e-bf9f-09134271bb14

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
    (h : ∀ a ∈ R₁, algebraMap Ω C a ∈ RC) (ι κ : Type) (S : Set ((ι → Ω) × (κ → Ω))) :
    spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) ''
        (spanOver R₁ (Prod.map (bcMap Ω Ω ι) (bcMap Ω Ω κ) '' S) : Set ((ι → Ω) × (κ → Ω)))) =
      spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' S) :=
  span_span R₁ RC h _
    (fun _ _ => Prod.ext (map_add (bcMap Ω C ι) _ _) (map_add (bcMap Ω C κ) _ _))
    (fun a _ => Prod.ext (bcMap_smul ι a _) (bcMap_smul κ a _)) _ (fun _ => rfl) S
end PositivityTheory.Xgn.TestFactsBaseChange
