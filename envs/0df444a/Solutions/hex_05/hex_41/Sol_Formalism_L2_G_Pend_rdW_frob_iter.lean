-- Prove2me | solution 1 for Formalism.L2.G.Pend.rdW_frob_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:18:06.778876+00:00
-- url     : https://prove2.me/submissions/4ab622d7-eee2-40b7-9db3-91c2e764106a

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Theorems.hex_4f.hex_41.Thm_Formalism_L2_G_Pend_rdW_frob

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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
namespace Formalism.L2.G.Pend
theorem _root_.solution (s : ℕ) (x : WQ p n) : rdW p n ((WittVector.frobenius^[s]) x) = (sigW p)^[s] (rdW p n x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply, ih, rdW_frob, ← Function.iterate_succ_apply]
end Formalism.L2.G.Pend
