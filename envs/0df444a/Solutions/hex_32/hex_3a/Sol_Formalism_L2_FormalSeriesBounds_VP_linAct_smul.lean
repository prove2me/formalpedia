-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.linAct_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:44:43.323681+00:00
-- url     : https://prove2.me/submissions/e32f5a78-2142-4112-ba38-ae8e195146ed

import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (φ : Pt C 1 dd) (c : C) (x : Fin dd → C) : linAct φ (c • x) = c • linAct φ x := by
  funext i
  simp only [linAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
end Formalism.L2.FormalSeriesBounds.VP
