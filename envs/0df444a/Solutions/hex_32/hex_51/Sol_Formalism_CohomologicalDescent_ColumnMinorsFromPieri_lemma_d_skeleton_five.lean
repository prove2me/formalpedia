-- Prove2me | solution 1 for Formalism.CohomologicalDescent.ColumnMinorsFromPieri.lemma_d_skeleton_five
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:36:02.128952+00:00
-- url     : https://prove2.me/submissions/4326af8e-b3b8-47b3-92e3-9f4b438f8fa3

import Definitions.hex_7b.hex_d6.Def_Formalism_PieriBlockIdeals_LemmaDGradedOfPieriReal
import Definitions.hex_c7.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LemmaDSkeletonFour
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Theorems.hex_23.hex_53.Thm_Formalism_CohomologicalDescent_LC_lemma_d_skeleton_four
import Theorems.hex_8d.hex_b2.Thm_Formalism_CohomologicalDescent_LP_pieri_rule
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.ColumnMinorsFromPieri
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution : LemmaDSkeleton5 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' hl hu h1 h2 h3 h4 hsym hpos hfd hdiag hhw h6 h8 h9
  have hF : LP.FormMod S.EW (B.restrict S.W) :=
    { gl := generators_satisfy_gl_relations S
      symm := fun x y => hsym _ _
      pos := fun x hx => hpos _ (fun h => hx (Subtype.ext h))
      adj := fun a b x y => h3 _ _ _ _
      diag := hdiag }
  have h7 := LP.pieri_rule K P S.W q S.EW (B.restrict S.W) lam2 hF hhw n
  have h5 : ∀ v : V, (∀ x : V, B x v = 0) → v = 0 := by
    intro v hv
    by_contra hne
    exact absurd (hv v) (ne_of_gt (hpos v hne))
  exact LC.lemma_d_skeleton_four O K V P q S B n w lam2 DelL xi lam l e i' hl hu h1 h2 h3 h4 h5 h6 h7 h8 h9
