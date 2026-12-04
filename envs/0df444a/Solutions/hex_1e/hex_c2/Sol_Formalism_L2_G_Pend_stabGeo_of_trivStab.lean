-- Prove2me | solution 1 for Formalism.L2.G.Pend.stabGeo_of_trivStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:53:16.361411+00:00
-- url     : https://prove2.me/submissions/16b7a302-599f-4cc7-a73f-b458df570072

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_86.hex_f2.Thm_Formalism_L2_G_Pend_gamAt_one
import Theorems.hex_9d.hex_61.Thm_Formalism_L2_G_Pend_SA_one
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat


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
variable (hfin : ∀ j c, (X.Lv.lev j c).FinClasses)
  (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
namespace Formalism.L2.G.Pend
theorem _root_.solution (h : ∀ j c, (X.Lv.lev j c).TrivStab) : StabGeo X Kc hfin ThR := by
  intro j c L0 La' ε h0 hε
  rw [h j c ε L0 (repOf_lat X.Lv hfin j (c, L0) h0) hε, gamAt_one, SA_one]
end Formalism.L2.G.Pend
