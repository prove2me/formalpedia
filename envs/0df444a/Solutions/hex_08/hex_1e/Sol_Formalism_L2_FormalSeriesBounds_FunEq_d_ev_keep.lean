-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.d_ev_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:54.750817+00:00
-- url     : https://prove2.me/submissions/2e4f4273-ffc5-41d1-ba39-c56db4c25365

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_62.hex_56.Thm_Formalism_L2_FormalSeriesBounds_Agr_trans
import Theorems.hex_de.hex_27.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_same
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution {f : PS C 2 dd} {B : Pt C 3 dd} (hB : ∀ j, constantCoeff (B j) = 0) (i : Fin dd)
    (hd : ∀ j, pderiv C ((0 : Fin 3), i) (B j) = 0) :
    pderiv C ((0 : Fin 3), i) (ev (n := 3) ![p3 0, B] f) = ev (n := 3) ![p3 0, B] (pderiv C ((0 : Fin 2), i) f) := by
  have hz : Z0 (![p3 0, B] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0p3 0 j
    · exact hB j
  rw [pderiv_eval_pair hz]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
  · rw [Finset.sum_eq_single i (fun j _ hj => by
        show _ * pderiv C _ (pt C (n := 3) dd 0 j) = 0
        rw [LiftedCoordinateEvaluation.pderiv_pt_same, if_neg hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h)]
    show _ * pderiv C _ (pt C (n := 3) dd 0 i) = _
    rw [LiftedCoordinateEvaluation.pderiv_pt_same, if_pos rfl, mul_one]
  · show _ * pderiv C _ (B j) = 0
    rw [hd j, mul_zero]
end Formalism.L2.FormalSeriesBounds.FunEq
