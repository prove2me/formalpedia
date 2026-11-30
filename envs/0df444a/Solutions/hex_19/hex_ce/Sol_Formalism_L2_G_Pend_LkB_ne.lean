-- Prove2me | solution 1 for Formalism.L2.G.Pend.LkB_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:41.055671+00:00
-- url     : https://prove2.me/submissions/e5aa39ce-abfd-4fd6-94d6-d87590790fac

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (x y : X.ZA j) (h : LkB X Kc j B x y ≠ 0) :
    (⟨y.1, y.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) = ⟨x.1, x.2.1⟩ := by
  by_contra hne
  refine h (Finset.sum_eq_zero fun a' _ => if_neg fun hy => hne ?_)
  subst hy
  rfl
end Formalism.L2.G.Pend
