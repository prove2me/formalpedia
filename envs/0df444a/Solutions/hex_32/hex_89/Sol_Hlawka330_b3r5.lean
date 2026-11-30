-- Prove2me | solution 1 for Hlawka330.b3r5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:48:23.776024+00:00
-- url     : https://prove2.me/submissions/f1d7985c-480d-4c19-a7a4-48d93767c1a4

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative277d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220396657283, 10220396657286), (10442174609604, 10442174609607), (10665321387936, 10665321387939),
  (10889824820823, 10889824820826), (11115673022997, 11115673023000), (11342854384579, 11342854384582), (11571357560846, 11571357560849),
  (11801171462517, 11801171462520), (12032285246518, 12032285246521), (12264688307213, 12264688307216), (12498370268053, 12498370268056),
  (12733320973632, 12733320973635), (12969530482118, 12969530482121), (13206989058042, 13206989058045), (13445687165407, 13445687165410),
  (13685615461133, 13685615461136), (13926764788775, 13926764788778), (14169126172537, 14169126172540), (14412690811539, 14412690811542),
  (14657450074341, 14657450074344), (14903395493691, 14903395493694), (15150518761507, 15150518761510), (15398811724064, 15398811724067),
  (15648266377379, 15648266377382), (15898874862786, 15898874862789), (16150629462692, 16150629462695), (16403522596503, 16403522596506),
  (16657546816707, 16657546816710), (16912694805113, 16912694805116), (17168959369238, 17168959369241), (17426333438832, 17426333438835),
  (17684810062527, 17684810062530), (17944382404623, 17944382404626), (18205043741985, 18205043741988), (18466787461062, 18466787461065),
  (18729607055002, 18729607055005), (18993496120886, 18993496120889), (19258448357048, 19258448357051), (19524457560498, 19524457560501),
  (19791517624431, 19791517624434), (20059622535821, 20059622535824), (20328766373102, 20328766373105), (20598943303927, 20598943303930),
  (20870147582996, 20870147582999), (21142373549965, 21142373549968), (21415615627421, 21415615627424), (21689868318919, 21689868318922),
  (21965126207089, 21965126207092), (22241383951802, 22241383951805), (22518636288390, 22518636288393), (22796878025929, 22796878025932),
  (23076104045573, 23076104045576), (23356309298937, 23356309298940), (23637488806532, 23637488806535), (23919637656251, 23919637656254),
  (24202751001895, 24202751001898), (24486824061745, 24486824061748), (24771852117180, 24771852117183), (25057830511332, 25057830511335),
  (25344754647782, 25344754647785), (25632619989291, 25632619989294), (25921422056572, 25921422056575), (26211156427097, 26211156427100),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative277d80n64[i.val]!⟩

theorem supportGridValidRelative277d80n64 : supportGridRelative277d80n64.Valid (277/197:ℚ) (277/197:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_0_valid : cap_relativeHlawka330Band3Box0050_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_1_valid : cap_relativeHlawka330Band3Box0050_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_2_valid : cap_relativeHlawka330Band3Box0050_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_3_valid : cap_relativeHlawka330Band3Box0050_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(32497/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_4_valid : cap_relativeHlawka330Band3Box0050_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_4) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156044952551/156250000000:ℚ),(270609/25000000:ℚ),(322551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_5_valid : cap_relativeHlawka330Band3Box0050_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2490385106541/2500000000000:ℚ),(304237/12500000:ℚ),(322017/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_6_valid : cap_relativeHlawka330Band3Box0050_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_6) (p:=(69/20:ℚ)) (caps:=![⟨(31035188579/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(31035188579/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(175277459/2500000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_7_valid : cap_relativeHlawka330Band3Box0050_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_7) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_8_valid : cap_relativeHlawka330Band3Box0050_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_9_valid : cap_relativeHlawka330Band3Box0050_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_9) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_10_valid : cap_relativeHlawka330Band3Box0050_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_10) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0050_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0050_11_valid : cap_relativeHlawka330Band3Box0050_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0050_11) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0050 : ChartReplay 64 101 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 31421941731544230721100534987463060227294814302400753965012194326544910906547167987072337973337199250836549587138771094074053701378065134126218222064556686756360092635578918576974653748430062110919274581227023240915503990647100035774131424944869252145856175730054373179141041080643873889875954522327321858480565379846683862452426215449965962148788595165087910133522312413495539760803396080685643372928404145486166037920298766632005995895598947629858733003854659692708872608299972890393849008335462030766061294570906868345323411858195361516076299843214107587519778114775083532786007122554235697523249994484335607109073859969431287107806776620437735687267501723488403659099566730095280721615684902819701412582014415475834057119486614929887826335760728194014603661844472089090393068560159163225337266585524553355229654765510993800282522531092122943884704846096988526649099578946573207703901787549067598725284603270896955352555790261192636853412228828152293858547913622485659495641246512768679116691148674407743285961419562435871277771701676588592885141064119878284219326625115700596430405776705933575245308579246656579454307269114445611264269918121743288986027443161527818225419872796098239502432972325287004069086571969223225845824368129228878369188772779017796088658492222891015351648203266283576801964939609035112001400547078244960032708525757361603768963471850892239243355892835240587490408172892674371046024214109133396983755318686032940053137717377168784783326696306096846844808412229534226694932079730185843929917044039670491380452092913186285035182962295603758931137488550701614387688862111078396257618241802790768297597649372590260483075360946476413469443795394124250207009423289531218607623195407022059494018333872960913945653936897271216358376053208642505279477807251878529462126047984412910603723705306266706426982158359611270665750674492706883126740186174918521620644151906263564597024114092251826426081295650382011217277354780554871686070380972463560250115423657485058533784825313266537124876066054068539750132189051721476220628079279934418945575291905082393120246299174933605454396587075447909700821509405991470803851735478664599136722516430755687912594279293127002690061581701068173776058829258032259623400061145267388471656639638745755313874096096808207872078617299708945782409782980836632323011711788207361873866373032191722933944126643328904771564646046336800040616949938406522298643608471626620751061756631420240695569273149354485433960078556568105753226065408187966234062518572997701496888271215886663464246394748205792827410833235843772839369794382530780989923254227721119593998045806050134837411 j.val
  caps := ![cap_relativeHlawka330Band3Box0050_0,cap_relativeHlawka330Band3Box0050_1,cap_relativeHlawka330Band3Box0050_2,cap_relativeHlawka330Band3Box0050_3,cap_relativeHlawka330Band3Box0050_4,cap_relativeHlawka330Band3Box0050_5,cap_relativeHlawka330Band3Box0050_6,cap_relativeHlawka330Band3Box0050_7,cap_relativeHlawka330Band3Box0050_8,cap_relativeHlawka330Band3Box0050_9,cap_relativeHlawka330Band3Box0050_10,cap_relativeHlawka330Band3Box0050_11]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0050_0 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930204155201561761783790582981031421122210321988828401643488656159223403021127692738346207563820604689396741373314186925856213980103385595120661637303498450366269087105604530991910503190156683549427734545209080879956356161052496716068424688566528 (-2263340077947462047/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_1 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3928343414517749184762726770664025043478844896394894921699469984587882509494316385744591399456438442406038874371688762854077410725383064117702771630461364438565503188718824682202153762189778493108453129946849254682557551649991603489314688186941696 (-452453696678004059/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_2 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929968638848038580963448934932111769740677941531500072642391789924696349639266390267696932052309031667673734035208577981045771286866715013512469381776023580496316774468821740356959285167666821046751127540372431684620315207291594213583017879765251 (-141450277317955533/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_3 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930125128811759794698943394470762770393765076729696252039989789157981405877111718260345167767095905225771126250472116016376376182411505751768160040059937048876519784580885356399115984527589499173223214042451148907288852865275707041610377932538115 (-565823649872794827/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_4 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3928725731376521784662056039376051327513504526270969074657487934502505396635954045916373904757296210969136867059217312428543153431776583675614373248877208617255885244744454040744458051055759148710983719126677958433983042202472937499905952328941827 (-1131244354689456639/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_5 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930037428793809203081261788559434647625421886176385849895044075145676931422280984243026412363218560432479574030140338447209127978555721467503821270101418573026490658402170982428946418833147205042136712580881620161466381691759278837833046365798659 (-1131622053717044357/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_6 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3927947605348522348024875237694736580228546662559182415907320647196757818302890014466737804869590048340598926950232660360418668372553368689359848693670847517711726362341065539059113566013489731235380178200983234966005338839894162814732296578609282 (-45240811832729097/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_7 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929438870310732280803992302743542693315658369467594767171372068462587891187642551616137103686245238038568251002986702140953088756911649945196355608114574104475388020304395852920477151451629277460712253804527503883364314800043699427045800082899203 (-2262899351722924109/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_8 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929043686267858737548776728505694204202302119406537717008520134381809549373318019084004401770178070331834619905019538726283998855700637034939289020728446923118030984089064884018306017830753346843336058215570746597949754890604614821779271043744003 (-2262671759327224801/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_9 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3927394446666839103432729934187252090809354708665520178793536025292756237333231085919845552424561044668533109484160623323380492205426489623765799965264920817696409094605295699541474440934917844481140552969468351240478387365893897011484114051489922 (-565430497309764091/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_10 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930300633035387806161721558383048957073273800861868376370237713571070646721004477292868506321632934603134372303756447823823687913843893811015104631036070700286497819729447503301977953883361332291436174354538379852778805666749542187758263749525632 (-565848915080811959/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_11 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929427539895582750607574456024306049514816331772822615652469697143604477994310224309597006641763569462971017720643646684407472416487901059863687663061335074372162696511658957336512934403368858170094448327745881339432102613080230798642814537023616 (-2262892808820160677/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_12 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930037506934602803085303541142478742537555355969878990127972492807874422522148022395856836394446178071552235084924903502274064539860379820982413951416035156509110539439032381831622602130300125694934490430039342830096997792428695974400855546757379 (-565811031279224223/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_13 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930037428793809203081250221398259778754996466827267555212652088143589801610906456823595710191516650507758294967041309931900075000276124047923476621769529209237080235189716161518719000632736661128012874675552635939338945468709291779826807643013379 (-17681594435884049/3906250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_14 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3927961879066917978305473533482484229040347984802700468825715644858239115197790040420102500328730349543136424370383862314214076518048187315293132485561640648527061352228713966307754060049277572343561368912976659110966554129738752573986762664554626 (-1131024388770009693/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_15 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929043764408652558697680821225214373168575016214899222555868752010951225943584876864972500218359373282304010966045901471334349696833044019232528256241774892177709627388068122381070413380164695787760449445580055807389598788734093967269227203100931 (-565667961411216593/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_16 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929043686267858737548736243441582163196265856982175868611945743358257106874026350041720037155867433131646200200402016847028616158161579509511110924445019755469872960396070301042733216013196664717150269242900703834838505730501380525075601340465411 (-2262671765493515413/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_17 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3927375614735452034175958475856554821690885222249832531871151600151682488369680839687297958204957425843137799992334218713297472770548437314439574293814718243756676830821971454538257655621711343499752790093297035745405512401536595037166541478314114 (-4523422339927533/1000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_18 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3930413129732010942117890446247631556360800648942374498135979861194767914140431294900167043116678368681797124721098220353189119779436386130007169595711834966405665220403192321413203756878735675457569076645651109234732399434778185622460815741874304 (-45269208199493739/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0050_19 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3929528211285360619029733021299225543360509532493108458584389318636034010860537404878506650657163388259749603674306179033160896649814336074790684696741953655898026181784177710837150021468758345610574955803197135954447796518952615902209954633867392 (-1131475395422857393/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0050 : ChartTree 101 12 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0050_0)
      (.leaf leaf_relativeHlawka330Band3Box0050_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0050_2)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0050_3)
                  (.leaf leaf_relativeHlawka330Band3Box0050_4)))
              (.leaf leaf_relativeHlawka330Band3Box0050_5))
            (.leaf leaf_relativeHlawka330Band3Box0050_6))
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0050_7)
              (.leaf leaf_relativeHlawka330Band3Box0050_8))
            (.leaf leaf_relativeHlawka330Band3Box0050_9)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0050_10)
          (.leaf leaf_relativeHlawka330Band3Box0050_11)))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0050_12)
              (.leaf leaf_relativeHlawka330Band3Box0050_13))
            (.leaf leaf_relativeHlawka330Band3Box0050_14))
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0050_15)
              (.leaf leaf_relativeHlawka330Band3Box0050_16))
            (.leaf leaf_relativeHlawka330Band3Box0050_17)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0050_18)
          (.leaf leaf_relativeHlawka330Band3Box0050_19))))

private def supportIndex_relativeHlawka330Band3Box0050 {n : ℕ} (start : ℕ) (h : start+n≤101)
    (j : Fin n) : Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0050_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0050.support (supportIndex_relativeHlawka330Band3Box0050 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0050_through101 : ∀ j : Fin 37, ((model_relativeHlawka330Band3Box0050.support (supportIndex_relativeHlawka330Band3Box0050 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0050 : ∀ j, ((model_relativeHlawka330Band3Box0050.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0050_through64 a
    rwa [hEq] at hValid
  by_cases ht101 : j.val<101
  · let a : Fin 37 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0050_through101 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0050_0_valid : leaf_relativeHlawka330Band3Box0050_0.Valid model_relativeHlawka330Band3Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0050_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_1_valid : leaf_relativeHlawka330Band3Box0050_1.Valid model_relativeHlawka330Band3Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0050_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_2_valid : leaf_relativeHlawka330Band3Box0050_2.Valid model_relativeHlawka330Band3Box0050 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0050_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_3_valid : leaf_relativeHlawka330Band3Box0050_3.Valid model_relativeHlawka330Band3Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0050_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_4_valid : leaf_relativeHlawka330Band3Box0050_4.Valid model_relativeHlawka330Band3Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0050_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_5_valid : leaf_relativeHlawka330Band3Box0050_5.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0050_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_6_valid : leaf_relativeHlawka330Band3Box0050_6.Valid model_relativeHlawka330Band3Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0050_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_7_valid : leaf_relativeHlawka330Band3Box0050_7.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0050_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_8_valid : leaf_relativeHlawka330Band3Box0050_8.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0050_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_9_valid : leaf_relativeHlawka330Band3Box0050_9.Valid model_relativeHlawka330Band3Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0050_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_10_valid : leaf_relativeHlawka330Band3Box0050_10.Valid model_relativeHlawka330Band3Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0050_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_11_valid : leaf_relativeHlawka330Band3Box0050_11.Valid model_relativeHlawka330Band3Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0050_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_12_valid : leaf_relativeHlawka330Band3Box0050_12.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0050_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_13_valid : leaf_relativeHlawka330Band3Box0050_13.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0050_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_14_valid : leaf_relativeHlawka330Band3Box0050_14.Valid model_relativeHlawka330Band3Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0050_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_15_valid : leaf_relativeHlawka330Band3Box0050_15.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0050_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_16_valid : leaf_relativeHlawka330Band3Box0050_16.Valid model_relativeHlawka330Band3Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0050_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_17_valid : leaf_relativeHlawka330Band3Box0050_17.Valid model_relativeHlawka330Band3Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0050_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_18_valid : leaf_relativeHlawka330Band3Box0050_18.Valid model_relativeHlawka330Band3Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0050_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0050_19_valid : leaf_relativeHlawka330Band3Box0050_19.Valid model_relativeHlawka330Band3Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0050_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0050 : tree_relativeHlawka330Band3Box0050.Valid model_relativeHlawka330Band3Box0050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0050_0_valid,leaf_relativeHlawka330Band3Box0050_1_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0050_2_valid,⟨leaf_relativeHlawka330Band3Box0050_3_valid,leaf_relativeHlawka330Band3Box0050_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0050_5_valid⟩,leaf_relativeHlawka330Band3Box0050_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0050_7_valid,leaf_relativeHlawka330Band3Box0050_8_valid⟩,leaf_relativeHlawka330Band3Box0050_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0050_10_valid,leaf_relativeHlawka330Band3Box0050_11_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0050_12_valid,leaf_relativeHlawka330Band3Box0050_13_valid⟩,leaf_relativeHlawka330Band3Box0050_14_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0050_15_valid,leaf_relativeHlawka330Band3Box0050_16_valid⟩,leaf_relativeHlawka330Band3Box0050_17_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0050_18_valid,leaf_relativeHlawka330Band3Box0050_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0050 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0050.orders model_relativeHlawka330Band3Box0050.signs := by
    simpa only [model_relativeHlawka330Band3Box0050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0050.orders model_relativeHlawka330Band3Box0050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0050.orders model_relativeHlawka330Band3Box0050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0050.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0050_0_valid
    · exact cap_relativeHlawka330Band3Box0050_1_valid
    · exact cap_relativeHlawka330Band3Box0050_2_valid
    · exact cap_relativeHlawka330Band3Box0050_3_valid
    · exact cap_relativeHlawka330Band3Box0050_4_valid
    · exact cap_relativeHlawka330Band3Box0050_5_valid
    · exact cap_relativeHlawka330Band3Box0050_6_valid
    · exact cap_relativeHlawka330Band3Box0050_7_valid
    · exact cap_relativeHlawka330Band3Box0050_8_valid
    · exact cap_relativeHlawka330Band3Box0050_9_valid
    · exact cap_relativeHlawka330Band3Box0050_10_valid
    · exact cap_relativeHlawka330Band3Box0050_11_valid
  have hExtra : model_relativeHlawka330Band3Box0050.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0050.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0050.signs i (model_relativeHlawka330Band3Box0050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0050 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0050 valid_relativeHlawka330Band3Box0050
private def model_relativeHlawka330Band3Box0051 : ChartReplay 64 98 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 71587599046059134187843769503588224806848973756084642730007755811990045791032734269347471607314647385652247424073771709890643873954563116026612403130438034983758433910107326576389568493722604366883068552231853163116219923423874505105525134307607581912726149332157230217880491600547653725919501818414874278093837625653813983068166605987153204728530362223832483656353372867321811206181683034650504715133217166227402793961758261833841710471854557728355674230087819317551796743609546060212763932152680816863957587777359178432999731917620015262148943265852979311803123873673245122115091278054495660679110302715268815492747706106570782659763669326008595766382797854207921559910685415703730605203902337828480011003614090984815664714155448665455896030108569557131869070275086542064325922626782782480055552046892077784654523840536276833048774530137372784010221987102113153769134143391981462499519807522474194130390103257188824845410459525156208797981761532004245849528956785050220112051695458400222509372398457364822975229362511986389234025003490173432339523765681533614513603970548474542980475511170154373326370326039264204394044030226802724153958156322333927173361669269114056404413881722776562885384858946938813430177595169105494482742983594902792802765410634716080873700710345316334535854810583397025550188626603078487590763377290304128490380557848334082790537425394689872826052237664545886517759068678002677708671253518875521600537806692076332238558047509483780081607449831476539617835965549668851539247348383457374437093136738431971064483272747942519197258093311687350574519838511691952992214251671437648542329952487986327803339708175412070701884007027003906619470841272171716796453024251733408311671402465735475098929705915649751981257912335486741783451692179899702572957115236246616817147269818775333631680025034950992598968574005257499978534378977800618021680325014072218089311918576961014308685811790668623695030373965681347477777246003949289964396385732152522704955807769077249522966439955892176131658583589139571139642007294553713612933657209201811286694568694753330560103557394315190132265362178304108850428183547637096167034453915687224378281162665774696668108224512658019061873065306009532291255347429100037331613768909455418089642823631281013313616083463210620115884974408373099585209299547897199675572806548588600489826689053479500010449055924015072098775076943050165244652919861902132601012046348592529176530522610286773693564964212554399872501055704436419431765748001887935750942199241839364098648220692458686116116403499851915 j.val
  caps := ![cap_relativeHlawka330Band3Box0050_1,cap_relativeHlawka330Band3Box0050_3,cap_relativeHlawka330Band3Box0050_7,cap_relativeHlawka330Band3Box0050_9,cap_relativeHlawka330Band3Box0050_11,cap_relativeHlawka330Band3Box0050_0,cap_relativeHlawka330Band3Box0050_10,cap_relativeHlawka330Band3Box0050_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0051_0 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929247737928277334984904979293624807157249528656551425252232495140696295530607701659276171724101101407369001046238725050986271800825029165613070872396603495560695439608988849444294152087294250382597668355024667150274447230069568320758287633891457 (-1131394651370619561/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_1 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929136934282193590894137119947888686972233323906899016772729011394764200241386837573852157579546759798721375624574126602586098650175546735703566761759891294123588257891908633588930514382865892247685547353366990126011974841884098517571718715084929 (-1131362748331893861/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_2 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929095728036752736888396653314069821721967151416251863523110144402568166262870647380374666315185691621115741599803194697020408571456451800304489656894180700826356213947302674784915795140028067573164358764082313073452031539050250117723861591933057 (-1131350881621609761/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_3 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929157433217188721468403553281401252294218060761917447169403532002978796532553461332504970068473540781779482101380994770688868917654177227831029424063437573956570934425412021910843900256395788578269940439228203523198466174964013394059600889413761 (-565684321394181057/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_4 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3928998025997152685143508844299957504231323558558228503510904133158612432171141999297087371344023510818918541311052699239263496146718020157462688981134683690763704475500569714739023573134557789131859506912367133130667394260265153277020336334299265 (-45252909827317803/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_5 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3913144665401391837254270592606027202288165966004307164872192292406956664442393992020149753619998030582916169546431491604408906653637062690607338297929839647075038177684488216267891614254352684884857006458545334074483848053055508722088727681302657 (-2253515806407728217/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_6 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929854266772355905993572526881190473304777838269392267601775046821864996162128412214209379911264464486053725310772914392521265071294214831240275707359884866992987965465813354588777236268219631341067813389087347843100963184019069037118226477056258 (-45262771263531009/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_7 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929511228686101546430317427399798214085580537681349627069107861167769666195248605236148533479673618955501200275093558243374168470396349400825707044632200402388199274686367882046474161811787288154003270724184492088157681819081351688244774264004739 (-22629409981215501/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_8 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929781517693015825015425824552290020442187740812523756031836841183488360517172538435080733535399619282598566659009251455060817742716926098500577693899690593589210706497263701699883323732828143802351412985556016548986029822390733794267496551776518 (-2828870879501223/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_9 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929697724714771082125661065729929197145504266478071836273188749978319367115445600230917006728411540120223461791623157323539196180785331759614283872362788402698289253341458302460800945303312917861533120504846534950313515872896732556226862632632582 (-565762097393294091/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_10 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929298425256740196030611591243357560770059131479393034871925592325557246928593232267471472207698783386085824515482318487863333340250345977647968546381985744081302611202717950664101514575607454920734725411014597491158962424582931880991121164173570 (-70713077824167627/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_11 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3928898526719286389294877089544425416004559043050630183171714233409293357181385325285253457925228949507512303589458440340909679482455846818771856865456509450175545094266905605662328525383341797966731044706124441183544168759849033605614411162026242 (-22625881733810637/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_12 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929180432657595590493324188108674232827831011817190779103705351734117438335203947384660377063560845672825508112721359071325371159108182871150718909011071605839241048885796426533364098596054641449782878945877690525395025868312317076105578129883398 (-282843818565256533/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_13 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3929047098415869380034514357288057594714862941996384440520691423247669562145856524888330915115608035413548041236362673152330207219120074024952575913902383101238571377365662287378447570833985828174724849833645756139547472195202126783471198581784838 (-1131336852540725007/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0051_14 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3927454536937529215599147649753860116989476892570580010882924915153847253946116613389955045657661888363772996469298263337424847588169994327441936342060446690835380764266556747179462410822581210307982906082009471957040033478727956592952528197353735 (-2261756594858015847/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0051 : ChartTree 98 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0051_0)
            (.leaf leaf_relativeHlawka330Band3Box0051_1))
          (.leaf leaf_relativeHlawka330Band3Box0051_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0051_3)
          (.leaf leaf_relativeHlawka330Band3Box0051_4)))
      (.leaf leaf_relativeHlawka330Band3Box0051_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0051_6)
            (.leaf leaf_relativeHlawka330Band3Box0051_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0051_8)
            (.leaf leaf_relativeHlawka330Band3Box0051_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0051_10)
            (.leaf leaf_relativeHlawka330Band3Box0051_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0051_12)
            (.leaf leaf_relativeHlawka330Band3Box0051_13))))
      (.leaf leaf_relativeHlawka330Band3Box0051_14))

private def supportIndex_relativeHlawka330Band3Box0051 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0051_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0051.support (supportIndex_relativeHlawka330Band3Box0051 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0051_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band3Box0051.support (supportIndex_relativeHlawka330Band3Box0051 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0051 : ∀ j, ((model_relativeHlawka330Band3Box0051.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0051 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0051_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0051 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0051_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0051_0_valid : leaf_relativeHlawka330Band3Box0051_0.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_1_valid : leaf_relativeHlawka330Band3Box0051_1.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_2_valid : leaf_relativeHlawka330Band3Box0051_2.Valid model_relativeHlawka330Band3Box0051 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0051_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_3_valid : leaf_relativeHlawka330Band3Box0051_3.Valid model_relativeHlawka330Band3Box0051 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_4_valid : leaf_relativeHlawka330Band3Box0051_4.Valid model_relativeHlawka330Band3Box0051 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_5_valid : leaf_relativeHlawka330Band3Box0051_5.Valid model_relativeHlawka330Band3Box0051 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0051_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_6_valid : leaf_relativeHlawka330Band3Box0051_6.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_7_valid : leaf_relativeHlawka330Band3Box0051_7.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_8_valid : leaf_relativeHlawka330Band3Box0051_8.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_9_valid : leaf_relativeHlawka330Band3Box0051_9.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_10_valid : leaf_relativeHlawka330Band3Box0051_10.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_11_valid : leaf_relativeHlawka330Band3Box0051_11.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_12_valid : leaf_relativeHlawka330Band3Box0051_12.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0051_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_13_valid : leaf_relativeHlawka330Band3Box0051_13.Valid model_relativeHlawka330Band3Box0051 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0051_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0051_14_valid : leaf_relativeHlawka330Band3Box0051_14.Valid model_relativeHlawka330Band3Box0051 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0051) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0051_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0051 : tree_relativeHlawka330Band3Box0051.Valid model_relativeHlawka330Band3Box0051 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0051_0_valid,leaf_relativeHlawka330Band3Box0051_1_valid⟩,leaf_relativeHlawka330Band3Box0051_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0051_3_valid,leaf_relativeHlawka330Band3Box0051_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0051_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0051_6_valid,leaf_relativeHlawka330Band3Box0051_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0051_8_valid,leaf_relativeHlawka330Band3Box0051_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0051_10_valid,leaf_relativeHlawka330Band3Box0051_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0051_12_valid,leaf_relativeHlawka330Band3Box0051_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0051_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0051 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0051.orders model_relativeHlawka330Band3Box0051.signs := by
    simpa only [model_relativeHlawka330Band3Box0051,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0051.orders model_relativeHlawka330Band3Box0051.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0051.orders model_relativeHlawka330Band3Box0051.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0051.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0050_1_valid
    · exact cap_relativeHlawka330Band3Box0050_3_valid
    · exact cap_relativeHlawka330Band3Box0050_7_valid
    · exact cap_relativeHlawka330Band3Box0050_9_valid
    · exact cap_relativeHlawka330Band3Box0050_11_valid
    · exact cap_relativeHlawka330Band3Box0050_0_valid
    · exact cap_relativeHlawka330Band3Box0050_10_valid
    · exact cap_relativeHlawka330Band3Box0050_2_valid
  have hExtra : model_relativeHlawka330Band3Box0051.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0051.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0051,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0051.signs i (model_relativeHlawka330Band3Box0051.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0051 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0051,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0051 valid_relativeHlawka330Band3Box0051
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0050 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0051 p ha hb X h he ht

#print axioms solution
