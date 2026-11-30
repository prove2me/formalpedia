-- Prove2me | solution 1 for GlobalTheory.SubringSeries.hasOrd_subst_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:24:57.39091+00:00
-- url     : https://prove2.me/submissions/bffb7a54-514c-4fa1-82b3-b17312a5b382

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_39.hex_8b.Thm_Formalism_FG_InjVAux_hasOrd_one_of_cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {f : PowerSeries K} (h1 : PowerSeries.coeff 1 f = 1) {a b : MvPowerSeries κ K}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {N : ℕ} (h : HasOrd (N + 1) (a - b)) :
    HasOrd (N + 2) (f.subst a - f.subst b - (a - b)) := by
  have haS := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hbS := PowerSeries.HasSubst.of_constantCoeff_zero hb
  have hg : Good N 1 a b := ⟨hasOrd_one_of_cc ha, hasOrd_one_of_cc hb, h⟩
  intro n hn
  rw [map_sub, map_sub, PowerSeries.coeff_subst haS, PowerSeries.coeff_subst hbS,
    ← finsum_sub_distrib (PowerSeries.coeff_subst_finite haS f n) (PowerSeries.coeff_subst_finite hbS f n),
    finsum_eq_single _ 1]
  · simp [h1]
  · intro e he
    rw [← smul_sub, ← map_sub]
    rcases Nat.eq_zero_or_pos e with rfl | h0
    · simp
    · rw [(hg.pow e).2.2 n (by omega), smul_zero]
end GlobalTheory.SubringSeries
