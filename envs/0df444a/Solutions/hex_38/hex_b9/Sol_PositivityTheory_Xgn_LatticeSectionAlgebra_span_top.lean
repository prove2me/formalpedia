-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeSectionAlgebra.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:51:21.658431+00:00
-- url     : https://prove2.me/submissions/b3f1ea6e-f4d1-43fa-901c-1abe64942a57

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_ab.hex_73.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeSectionAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeSectionAlgebra
namespace PositivityTheory.Xgn.LatticeSectionAlgebra
theorem _root_.solution {Ω : Type} [Field Ω] {r : ℕ} (f : Fin r → (Fin r → Ω))
    (hf : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = ⊤ :=
  hf.span_eq_top_of_card_eq_finrank' (by simp)
end PositivityTheory.Xgn.LatticeSectionAlgebra
