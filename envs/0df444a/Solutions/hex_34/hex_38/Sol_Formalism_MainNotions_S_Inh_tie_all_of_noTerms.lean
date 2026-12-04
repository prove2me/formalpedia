-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.tie_all_of_noTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:21:42.497502+00:00
-- url     : https://prove2.me/submissions/8e771b2e-34d0-420a-b29f-7fc1b6b3c263

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Theorems.hex_f0.hex_24.Thm_Formalism_MainNotions_S_Inh_tie_termTie_of_noTerms
import Theorems.hex_27.hex_fe.Thm_Formalism_MainNotions_S_Inh_tie_loopTie_of_noTerms
import Theorems.hex_fe.hex_d9.Thm_Formalism_MainNotions_S_Inh_tie_termLocs_of_noTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (Cw : ℝ) (h : ∀ u u', IsEmpty (D.s.Term u u'))
    (hR : ∀ u, tie_HRows D u) (hRp : ∀ u, tie_HRowsPos D u) (hA : ∀ u u', tie_HAmp D large₂ u u' Cw) :
    ∃ X : TermTie D, (∀ u u', Nonempty (LoopTie D large₂ X u u' Cw)) ∧ Nonempty (Formalism.MainNotions.S.LocalSplitGroups.TermLocs D X) := by
  obtain ⟨X⟩ := tie_termTie_of_noTerms D h
  exact ⟨X, fun u u' => tie_loopTie_of_noTerms D large₂ X u u' Cw (h u u') (hR u) (hA u u'),
    tie_termLocs_of_noTerms D X h hRp⟩
end Formalism.MainNotions.S.Inh
