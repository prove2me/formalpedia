-- Prove2me | solution 1 for Formalism.L2.G.Pend.kapStab_of_trivStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:36:58.955469+00:00
-- url     : https://prove2.me/submissions/1bd53db0-c9cd-479c-a9db-7620d6623226

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_d2.hex_c0.Thm_Formalism_L2_G_Pend_kapG_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
variable (hp0 : (p : Kc) ≠ 0)
include hp0
omit hp0
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
include hp0
namespace Formalism.L2.G.Pend
theorem _root_.solution (h : ∀ j c, (X.Lv.lev j c).TrivStab) : KapStab X Kc := by
  intro j c L γ hL hγ
  rw [h j c γ L hL hγ, kapG_one X Kc hp0]
end Formalism.L2.G.Pend
