-- Prove2me | solution 1 for Formalism.L2.G.Pend.dualT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:12:42.959415+00:00
-- url     : https://prove2.me/submissions/71a1f70f-e799-4186-beb1-784724700741

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_82.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SubstZOfXCoordZA
import Theorems.hex_bb.hex_d9.Thm_Formalism_L2_G_Pend_sum_parity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open scoped Kronecker Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
variable {X} {j : ℕ} {La : X.Lt j} {La' : X.Lt (j + 1)} (φ : Frm X j La La')
namespace Formalism.L2.G.Pend
theorem _root_.solution {n' : ℕ} (B : OmBasis p n') (he : Even n') (ε : ℕ) (hε : ε < 2) (P : Fin n' → Prop) [DecidablePred P]
    (hP : ∀ s, P s ↔ s.val % 2 = ε) (r r' : Fin (n' / 2)) :
    ∑ s ∈ univ.filter P, (sigW p)^[s.val] (B.om r) * (sigW p)^[s.val] (B.omS r') = if r = r' then 1 else 0 := by
  rw [sum_parity he ε hε P hP (fun n => (sigW p)^[n] (B.om r) * (sigW p)^[n] (B.omS r'))]
  have h0 := congrArg ((sigW p)^[ε]) (B.dual r r')
  rw [← RingHom.coe_pow, map_sum] at h0
  rw [apply_ite (⇑((sigW p) ^ ε)), map_one, map_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.coe_pow, ← Function.iterate_add_apply, iterate_map_mul]
end Formalism.L2.G.Pend
