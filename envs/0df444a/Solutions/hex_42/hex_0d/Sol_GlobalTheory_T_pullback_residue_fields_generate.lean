-- Prove2me | solution 1 for GlobalTheory.T.pullback_residue_fields_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:15.468026+00:00
-- url     : https://prove2.me/submissions/0ec0310f-e737-4af8-ad71-81072b15c214

import Mathlib
import Definitions.hex_54.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerate
import Mathlib
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerateStatement
import Theorems.hex_ad.hex_37.Thm_GlobalTheory_closure_range_residueFieldMap_pullback_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y S : AlgebraicGeometry.Scheme.{0}) (f : X ⟶ S) (g : Y ⟶ S) (t : ↑(CategoryTheory.Limits.pullback f g)), Subfield.closure (Set.range ((CategoryTheory.Limits.pullback.fst f g).residueFieldMap t).hom ∪ Set.range ((CategoryTheory.Limits.pullback.snd f g).residueFieldMap t).hom) = ⊤ := by
  first | exact @GlobalTheory.closure_range_residueFieldMap_pullback_eq_top | exact GlobalTheory.closure_range_residueFieldMap_pullback_eq_top | (intros; apply GlobalTheory.closure_range_residueFieldMap_pullback_eq_top <;> assumption)
end _root_.GlobalTheory.T
