-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ValuationNonnegativity.v_pow_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:01:49.097379+00:00
-- url     : https://prove2.me/submissions/460f7a4b-de89-4ef0-a892-db678e98a89d

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9f.hex_ba.Def_Formalism_LocalToGlobal_CharacterGerms_IndependenceBoundRaw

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
open Formalism.L2.FormalSeriesBounds.ValuationNonnegativity
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.ValuationNonnegativity
theorem _root_.solution {a : C} {t : ℝ} (h : V.v a = (t : WithTop ℝ)) (k : ℕ) :
    V.v (a ^ k) = (((k : ℝ) * t : ℝ) : WithTop ℝ) := by
  rw [V.v.map_pow, h, ← WithTop.coe_nsmul, nsmul_eq_mul]
end Formalism.L2.FormalSeriesBounds.ValuationNonnegativity
