-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FBChart.rawCol_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:09:07.176507+00:00
-- url     : https://prove2.me/submissions/a5aa6d59-08be-4733-bbb1-3482a752f95a

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_0b.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_coeff_eval_second_zero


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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds
namespace FBChart
theorem _root_.solution (v : Fin dd → C) : Y.rawCol.sg v = un1 (Y.sgP v) := by
  ext μ
  show -∑ i, v i * MvPowerSeries.coeff (μ.mapDomain (fun x : Fin dd => ((0 : Fin 2), x)) +
      Finsupp.single ((1 : Fin 2), i) 1) Y.h =
    MvPowerSeries.coeff (μ.mapDomain fun x : Fin dd => ((0 : Fin 1), x)) (Y.sgP v)
  simp only [FBChart.sgP, map_neg, map_sum, MvPowerSeries.coeff_C_mul, coeff_eval_second_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [MvPowerSeries.coeff_pderiv, Finsupp.mapDomain_notin_range]
  · simp
  · rintro ⟨x, hx⟩
    simp at hx
end FBChart
end Formalism.L2.FormalSeriesBounds
