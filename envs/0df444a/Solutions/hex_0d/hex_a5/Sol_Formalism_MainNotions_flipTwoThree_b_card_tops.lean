-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_card_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:54.718068+00:00
-- url     : https://prove2.me/submissions/4f040512-99db-473a-8ad8-67a802049372

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_bc.hex_6d.Thm_Formalism_MainNotions_flipTwoThree_b_mem_tops
import Theorems.hex_29.hex_5b.Thm_Formalism_BasicNotions_factTopsThick


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : (tops D).card = D.host.TT.card := by
  classical
  have hF := Formalism.BasicNotions.factTopsThick D.R D.host
  rw [← hF.2.2.2.1]
  symm
  refine Finset.card_bij (fun g hg => D.eTau.symm ⟨g, hF.1 g hg⟩) ?_ ?_ ?_
  · intro g hg
    rw [b_mem_tops]
    unfold IsTop plc
    rw [Equiv.apply_symm_apply]
    exact hg
  · intro g hg g' hg' h
    exact congrArg Subtype.val (D.eTau.symm.injective h)
  · intro τ hτ
    rw [b_mem_tops] at hτ
    refine ⟨plc D τ, hτ, ?_⟩
    apply D.eTau.injective
    rw [Equiv.apply_symm_apply]
    rfl
end Formalism.MainNotions.flipTwoThree
