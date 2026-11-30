-- Prove2me | solution 1 for Formalism.MainNotions.J.family_dyadic_order_consequences
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:11.253718+00:00
-- url     : https://prove2.me/submissions/b72cf1a6-f5f1-446d-9a75-0385c1c30541

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_eb.hex_1e.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLc
import Theorems.hex_49.hex_d3.Thm_Formalism_MainNotions_J_dyadic_order_consequences

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.GlobalTheoryTheory
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ)
    (h : ∀ x (i : Fm.Ix x), UnusedSlot33.Conclusion4 (Fm.D x i) C) : LocalQuadraticParts.SmallOrderPrimeBoundsFamily Fm := by
  exact ⟨C, fun x i => dyadic_order_consequences _ C (h x i)⟩
end Formalism.MainNotions.J
