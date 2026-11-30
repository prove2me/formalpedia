-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.d_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:41.686126+00:00
-- url     : https://prove2.me/submissions/95d233a9-1957-4075-b91d-ae01d7f8200d

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_de.hex_27.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_same
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_42.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_pderiv_eval_single
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
open PartialDerivEval FirstUnitSeriesIntegrality MulLFrob LiftedCoordinateEvaluation MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
theorem _root_.solution (B : Pt C 1 dd) (j k : Fin dd) :
    pderiv C ((1 : Fin 2), j) (comp1 B (pt C (n := 2) dd 1) k) =
      ev ![pt C (n := 2) dd 1] (pderiv C ((0 : Fin 1), j) (B k)) := by
  show pderiv C ((1 : Fin 2), j) (ev ![pt C (n := 2) dd 1] (B k)) = _
  rw [pderiv_eval_single (fun j => z0_pt 1 j), Finset.sum_eq_single j]
  · rw [pderiv_pt_same, if_pos rfl, mul_one]
  · intro m _ hm
    rw [pderiv_pt_same, if_neg hm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h
end Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
