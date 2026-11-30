-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.ev_zero_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:08:32.625233+00:00
-- url     : https://prove2.me/submissions/ad827fd5-fda9-40d5-993b-d0ca569d04d8

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution {n : ℕ} (f : PS C 1 dd) : ev (n := n) ![(0 : Pt C n dd)] f = MvPowerSeries.C (constantCoeff f) := by
  unfold ev
  have : (fun p : Fin 1 × Fin dd => (![(0 : Pt C n dd)] : Fin 1 → Pt C n dd) p.1 p.2) = 0 := by
    funext p; obtain ⟨k, j⟩ := p; fin_cases k; rfl
  rw [this, subst_zero_eq_C_constantCoeff, show algebraMap C C = RingHom.id C from rfl, map_id]
  rfl
end Formalism.L2.FormalSeriesBounds.MulLFrob
