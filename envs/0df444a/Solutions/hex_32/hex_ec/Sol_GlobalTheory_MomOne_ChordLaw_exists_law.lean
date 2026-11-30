-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.exists_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:12:10.547808+00:00
-- url     : https://prove2.me/submissions/2b2e2153-b515-4a7e-bf41-67305846fdab

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_97.hex_7e.Thm_GlobalTheory_MomOne_ChordLaw_third_eqn
import Theorems.hex_49.hex_5c.Thm_GlobalTheory_MomOne_ChordLaw_third_flow
import Theorems.hex_23.hex_32.Thm_GlobalTheory_MomOne_ChordLaw_neg_eqn
import Theorems.hex_19.hex_6e.Thm_GlobalTheory_MomOne_ChordLaw_neg_flow
import Theorems.hex_dc.hex_71.Thm_GlobalTheory_MomOne_ChordLaw_eqn_sub
import Theorems.hex_1f.hex_1a.Thm_GlobalTheory_MomOne_ChordLaw_cc_fu
import Theorems.hex_72.hex_15.Thm_GlobalTheory_MomOne_ChordLaw_ne_zero_of_cc
import Theorems.hex_e9.hex_54.Thm_GlobalTheory_MomOne_ChordLaw_exists_div
import Theorems.hex_da.hex_f7.Thm_GlobalTheory_MomOne_ChordLaw_const_smul_pderiv
import Theorems.hex_d7.hex_ae.Thm_GlobalTheory_MomOne_ChordLaw_eqn_subst
import Theorems.hex_63.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_wSer_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {R : Type} [CommRing R] {σ : Type}
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution [IsDomain R] (W : WeierstrassCurve R) :
    ∃ (F G : MvPowerSeries (Fin 2) R) (w : Fin 2 → MvPowerSeries (Fin 2) R),
      constantCoeff F = 0 ∧ constantCoeff G = 0 ∧ eqn (up _ W) F G = 0 ∧
      ∀ i, constantCoeff (w i) = 0 ∧ eqn (up _ W) (X i) (w i) = 0 ∧
        fu (up _ W) (X i) (w i) * pderiv R i F = fu (up _ W) F G := by
  haveI : IsDomain (MvPowerSeries (Fin 2) R) := NoZeroDivisors.to_isDomain _
  set V := up (Fin 2) W with hV
  have hw : ∀ i : Fin 2, ∃ w : MvPowerSeries (Fin 2) R, constantCoeff w = 0 ∧ eqn V (X i) w = 0 := by
    intro i
    have hX : constantCoeff (X i : MvPowerSeries (Fin 2) R) = 0 := constantCoeff_X i
    refine ⟨PowerSeries.subst (X i) (GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W),
      PowerSeries.constantCoeff_subst_eq_zero hX _ (by simp [GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer]), ?_⟩
    have h0 : eqn (W.map PowerSeries.C) PowerSeries.X (GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W) = 0 := by
      have := GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer_eq W
      simp only [eqn, WeierstrassCurve.map]
      linear_combination -this
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero hX
    have := (eqn_subst W hX PowerSeries.X (GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W)).1
    rw [h0, PowerSeries.subst_X hs, ← PowerSeries.coe_substAlgHom hs, map_zero,
      PowerSeries.coe_substAlgHom] at this
    exact this.symm
  choose w hw0 hwe using hw
  obtain ⟨l, hl0, hl⟩ := exists_div
    (a := 1 - V.a₁ * X 1 - V.a₂ * X 1 ^ 2 - V.a₃ * (w 0 + w 1) - V.a₄ * X 1 * (w 0 + w 1)
      - V.a₆ * (w 0 ^ 2 + w 0 * w 1 + w 1 ^ 2))
    (b := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 + V.a₁ * w 0 + V.a₂ * (X 0 + X 1) * w 0 + V.a₄ * w 0 ^ 2)
    (by simp [hw0]) (by simp only [map_add, map_mul, map_pow, hw0, constantCoeff_X]; ring)
  have hsl : w 0 - w 1 = l * (X 0 - X 1) := by
    have := eqn_sub (hwe 0) (hwe 1)
    rw [← hl] at this
    refine mul_left_cancel₀ ?_ (this.trans (mul_assoc _ _ _))
    exact ne_zero_of_cc (by simp [hw0])
  set n := w 1 - l * X 1 with hn
  have hn0 : constantCoeff n = 0 := by simp [hn, hw0]
  have e : ∀ i, w i = l * X i + n := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [hn]; linear_combination hsl
    · simp only [Fin.mk_one]; rw [hn]; ring
  have hk : constantCoeff (k3 V l) = 1 := by simp [k3, hl0]
  obtain ⟨u, hu0, hu⟩ := exists_div (b := -(k3 V l * (X 0 + X 1)) - k2 V l n) hk
    (by simp [k2, hl0, hn0])
  have hne : (X 0 : MvPowerSeries (Fin 2) R) ≠ X 1 := by
    intro h
    have := congrArg (pderiv R 0) h
    simp [pderiv_X_of_ne] at this
  have he : ∀ i, eqn V (X i) (l * X i + n) = 0 := fun i => e i ▸ hwe i
  have hj : ∀ i, fu V (X i) (l * X i + n) ≠ 0 := fun i =>
    ne_zero_of_cc (cc_fu (by simp) (by simp [hn0]))
  have h3 := (third_eqn (he 0) (he 1) hne hu).1
  have hN : constantCoeff (1 - V.a₁ * u - V.a₃ * (l * u + n)) = 1 := by simp [hu0, hn0]
  obtain ⟨F, hF0, hF⟩ := exists_div (b := -u) hN (by simp [hu0])
  obtain ⟨G, hG0, hG⟩ := exists_div (b := -(l * u + n)) hN (by simp [hu0, hn0])
  have j3 : fu V u (l * u + n) ≠ 0 := ne_zero_of_cc (cc_fu hu0 (by simp [hu0, hn0]))
  refine ⟨F, G, w, hF0, hG0, neg_eqn h3 (ne_zero_of_cc hN) hF hG, fun i => ⟨hw0 i, hwe i, ?_⟩⟩
  have hC := const_smul_pderiv W (fu V (X i) (w i)) i
  have := neg_flow hC h3 (ne_zero_of_cc hN) hF hG j3 ?_
  · simpa using this
  have d : ∀ i, (fu V (X i) (w i) • pderiv R i) (X i) = fu V (X i) (l * X i + n) := by
    intro i; rw [← e]; simp
  fin_cases i
  · refine third_flow hC (he 0) (he 1) hne hu (ne_zero_of_cc hk) (hj 0) (hj 1) ?_ ?_
    · exact d 0
    · simp [pderiv_X_of_ne]
  · refine third_flow hC (he 1) (he 0) hne.symm (by rw [hu, add_comm]) (ne_zero_of_cc hk)
      (hj 1) (hj 0) ?_ ?_
    · exact d 1
    · simp [pderiv_X_of_ne]
end GlobalTheory.MomOne.ChordLaw
