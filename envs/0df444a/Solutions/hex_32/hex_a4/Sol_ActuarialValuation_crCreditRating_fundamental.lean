-- Prove2me | solution 1 for ActuarialValuation.crCreditRating_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-12T06:24:23.993021+00:00
-- url     : https://prove2.me/submissions/9909d36f-2737-4078-9708-1684e633cb20

import Mathlib
import Definitions.hex_92.hex_d7.Def_actuarial_crBondPrice
import Definitions.hex_d3.hex_d3.Def_actuarial_crBondYield
import Definitions.hex_42.hex_1c.Def_actuarial_crCreditLossPV
import Definitions.hex_0f.hex_b0.Def_actuarial_crCreditSpread
import Definitions.hex_fa.hex_b6.Def_actuarial_crDebtPayoff
import Definitions.hex_53.hex_4a.Def_actuarial_crDefault
import Definitions.hex_0d.hex_b0.Def_actuarial_crEquityLoss
import Definitions.hex_38.hex_87.Def_actuarial_crEquityPayoff
import Definitions.hex_55.hex_21.Def_actuarial_crExpectedDebt
import Definitions.hex_d5.hex_5f.Def_actuarial_crExpectedEquity
import Definitions.hex_80.hex_5d.Def_actuarial_crRatingBondPV
import Definitions.hex_40.hex_7f.Def_actuarial_crRatingExpectedPay
import Definitions.hex_d9.hex_3d.Def_actuarial_crRatingTwoStep
import Definitions.hex_b8.hex_48.Def_actuarial_crRecoveryPayoff
import Definitions.hex_e9.hex_84.Def_actuarial_crRiskfreeBond
set_option autoImplicit false
noncomputable section
open ActuarialValuation
theorem solution {m : ℕ} (p : Fin m → ℝ) (assets : Fin m → ℝ) (face discount : ℝ) (P : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (hp : ∀ j, 0≤p j) (hn : (∑ j : Fin m, p j)=1) (ha : ∀ j, 0≤assets j) (hf : 0≤face) (hd : 0≤discount) (hP : ∀ j, (∑ k : Fin 3, P j k)=1) : (crBondPrice p assets face discount≤crRiskfreeBond face discount) ∧ ((∑ k : Fin 3, crRatingTwoStep P i k)=1) ∧ (crCreditLossPV face discount (crBondPrice p assets face discount)≥0) := by
  classical

  have hb : crBondPrice p assets face discount ≤ crRiskfreeBond face discount := by
    have hdisc := hd
    let debt := face
    unfold crBondPrice crRiskfreeBond crExpectedDebt crDebtPayoff
    rw [mul_comm face discount]
    apply mul_le_mul_of_nonneg_left _ hdisc
    calc
      (∑ i : Fin m, p i * min (assets i) face) ≤ ∑ i : Fin m, p i * face :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i))
      _ = face := by rw [← Finset.sum_mul, hn]; ring
  have hm : (∑ k : Fin 3, crRatingTwoStep P i k) = 1 := by
    unfold crRatingTwoStep
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP]
    simpa using hP i
  exact ⟨hb, hm, sub_nonneg.mpr hb⟩

#print axioms solution
