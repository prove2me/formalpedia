-- Prove2me | solution 1 for Hlawka330.b2r12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:18:15.703606+00:00
-- url     : https://prove2.me/submissions/c76dd58f-7ad9-44f8-90e0-0ab4b8f354b9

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

def gridExponentsRelative137d40n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221391790365, 10221391790368), (10444192637219, 10444192637222), (10668389954826, 10668389954829),
  (10893971456634, 10893971456637), (11120925143861, 11120925143864), (11349239294661, 11349239294664), (11578902453862, 11578902453865),
  (11809903423211, 11809903423214), (12042231252116, 12042231252119), (12275875228842, 12275875228845), (12510824872130, 12510824872133),
  (12747069923228, 12747069923231), (12984600338287, 12984600338290), (13223406281126, 13223406281129), (13463478116317, 13463478116320),
  (13704806402594, 13704806402597), (13947381886559, 13947381886562), (14191195496659, 14191195496662), (14436238337434, 14436238337437),
  (14682501684016, 14682501684019), (14929976976858, 14929976976861), (15178655816686, 15178655816689), (15428529959670, 15428529959673),
  (15679591312785, 15679591312788), (15931831929367, 15931831929370), (16185244004847, 16185244004850), (16439819872657, 16439819872660),
  (16695552000296, 16695552000299), (16952432985550, 16952432985553), (17210455552858, 17210455552861), (17469612549820, 17469612549823),
  (17729896943830, 17729896943833), (17991301818846, 17991301818849), (18253820372269, 18253820372272), (18517445911944, 18517445911947),
  (18782171853262, 18782171853265), (19047991716378, 19047991716381), (19314899123517, 19314899123520), (19582887796380, 19582887796383),
  (19851951553640, 19851951553643), (20122084308524, 20122084308527), (20393280066477, 20393280066480), (20665532922910, 20665532922913),
  (20938837061015, 20938837061018), (21213186749661, 21213186749664), (21488576341355, 21488576341358), (21765000270271, 21765000270274),
  (22042453050343, 22042453050346), (22320929273417, 22320929273420), (22600423607465, 22600423607468), (22880930794854, 22880930794857),
  (23162445650666, 23162445650669), (23444963061079, 23444963061082), (23728477981785, 23728477981788), (24012985436467, 24012985436470),
  (24298480515317, 24298480515320), (24584958373599, 24584958373602), (24872414230256, 24872414230259), (25160843366554, 25160843366557),
  (25450241124771, 25450241124774), (25740602906924, 25740602906927), (26031924173525, 26031924173528), (26324200442382, 26324200442385),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative137d40n64[i.val]!⟩

theorem supportGridValidRelative137d40n64 : supportGridRelative137d40n64.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0120_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_0_valid : cap_relativeHlawka330Band2Box0120_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_1_valid : cap_relativeHlawka330Band2Box0120_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_2_valid : cap_relativeHlawka330Band2Box0120_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_3_valid : cap_relativeHlawka330Band2Box0120_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_4_valid : cap_relativeHlawka330Band2Box0120_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_5_valid : cap_relativeHlawka330Band2Box0120_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_6_valid : cap_relativeHlawka330Band2Box0120_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_7_valid : cap_relativeHlawka330Band2Box0120_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_8 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(200000000049/200000000000:ℚ),(18949/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_8_valid : cap_relativeHlawka330Band2Box0120_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(997536199177/1000000000000:ℚ),(237087/20000000:ℚ),(237087/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_9_valid : cap_relativeHlawka330Band2Box0120_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_9) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499493511921/2500000000000:ℚ),(362051/100000000:ℚ),(4737/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_10_valid : cap_relativeHlawka330Band2Box0120_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_10) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_11 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(200000000049/200000000000:ℚ),(18949/50000000:ℚ),(18949/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_11_valid : cap_relativeHlawka330Band2Box0120_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_11) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_12 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998402318361/5000000000000:ℚ),(225023/100000000:ℚ),(36203/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_12_valid : cap_relativeHlawka330Band2Box0120_12.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_12) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_13 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(4991159708459/5000000000000:ℚ),(453569/50000000:ℚ),(453569/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_13_valid : cap_relativeHlawka330Band2Box0120_13.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_13) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_14 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4997546137417/5000000000000:ℚ),(249519/50000000:ℚ),(44997/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_14_valid : cap_relativeHlawka330Band2Box0120_14.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_14) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_15 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9992524602091/10000000000000:ℚ),(249477/50000000:ℚ),(249477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_15_valid : cap_relativeHlawka330Band2Box0120_15.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_15) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_16 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498987085743/2500000000000:ℚ),(36203/10000000:ℚ),(36203/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_16_valid : cap_relativeHlawka330Band2Box0120_16.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_16) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_17 : RectangleCap := ⟨⟨(1/8:ℚ),(5/32:ℚ),(5/32:ℚ),(3/16:ℚ)⟩,⟨(4986815176123/5000000000000:ℚ),(453261/50000000:ℚ),(1463731/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_17_valid : cap_relativeHlawka330Band2Box0120_17.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_17) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_18 : RectangleCap := ⟨⟨(5/32:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4985077001123/5000000000000:ℚ),(1463731/100000000:ℚ),(118463/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_18_valid : cap_relativeHlawka330Band2Box0120_18.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_18) (p:=(17/5:ℚ)) (caps:=![⟨(18154658687/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_19 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499493511921/2500000000000:ℚ),(4737/12500000:ℚ),(362051/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_19_valid : cap_relativeHlawka330Band2Box0120_19.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_19) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_20 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998987024611/5000000000000:ℚ),(362051/100000000:ℚ),(199963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_20_valid : cap_relativeHlawka330Band2Box0120_20.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_20) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_21 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998402318361/5000000000000:ℚ),(36203/10000000:ℚ),(225023/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_21_valid : cap_relativeHlawka330Band2Box0120_21.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_21) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_22 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4997546137417/5000000000000:ℚ),(44997/20000000:ℚ),(249519/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_22_valid : cap_relativeHlawka330Band2Box0120_22.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_22) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_23 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4998830464467/5000000000000:ℚ),(225023/100000000:ℚ),(225023/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_23_valid : cap_relativeHlawka330Band2Box0120_23.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_23) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_24 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(9994110927091/10000000000000:ℚ),(8287/2000000:ℚ),(8287/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_24_valid : cap_relativeHlawka330Band2Box0120_24.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_24) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_25 : RectangleCap := ⟨⟨(1/8:ℚ),(9/64:ℚ),(1/8:ℚ),(9/64:ℚ)⟩,⟨(998532039177/1000000000000:ℚ),(787099/100000000:ℚ),(787099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_25_valid : cap_relativeHlawka330Band2Box0120_25.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_25) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_26 : RectangleCap := ⟨⟨(1/8:ℚ),(9/64:ℚ),(9/64:ℚ),(5/32:ℚ)⟩,⟨(9981947195043/10000000000000:ℚ),(786867/100000000:ℚ),(1027177/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_26_valid : cap_relativeHlawka330Band2Box0120_26.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_26) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_27 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(7/64:ℚ),(1/8:ℚ)⟩,⟨(19984521648207/20000000000000:ℚ),(82857/20000000:ℚ),(291779/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_27_valid : cap_relativeHlawka330Band2Box0120_27.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_27) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_28 : RectangleCap := ⟨⟨(1/8:ℚ),(9/64:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(4991909952209/5000000000000:ℚ),(787099/100000000:ℚ),(453569/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_28_valid : cap_relativeHlawka330Band2Box0120_28.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_28) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_29 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(312233368231/312500000000:ℚ),(291779/50000000:ℚ),(124719/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_29_valid : cap_relativeHlawka330Band2Box0120_29.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_29) (p:=(17/5:ℚ)) (caps:=![⟨(5399100661/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_30 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(9993317764591/10000000000000:ℚ),(249477/50000000:ℚ),(8287/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_30_valid : cap_relativeHlawka330Band2Box0120_30.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_30) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_31 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/8:ℚ),(9/64:ℚ)⟩,⟨(9981947195043/10000000000000:ℚ),(1027177/100000000:ℚ),(786867/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_31_valid : cap_relativeHlawka330Band2Box0120_31.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_31) (p:=(17/5:ℚ)) (caps:=![⟨(6344284133/5000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_32 : RectangleCap := ⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(1999664468331/2000000000000:ℚ),(17211/10000000:ℚ),(17211/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_32_valid : cap_relativeHlawka330Band2Box0120_32.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_32) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1719832309/10000000000000:ℚ)⟩,⟨(1719832309/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1719832309/10000000000000:ℚ),(1719832309/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_33 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(9/64:ℚ),(5/32:ℚ)⟩,⟨(9978576357613/10000000000000:ℚ),(513437/50000000:ℚ),(513437/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_33_valid : cap_relativeHlawka330Band2Box0120_33.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_33) (p:=(17/5:ℚ)) (caps:=![⟨(6344284133/5000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(6344284133/5000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_34 : RectangleCap := ⟨⟨(1/16:ℚ),(5/64:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(9997495652959/10000000000000:ℚ),(172099/100000000:ℚ),(55587/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_34_valid : cap_relativeHlawka330Band2Box0120_34.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_34) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(1719832309/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1719832309/10000000000000:ℚ),(1719832309/10000000000000:ℚ)⟩,⟨(1719832309/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_35 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(3998865988747/4000000000000:ℚ),(55587/20000000:ℚ),(14063/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_35_valid : cap_relativeHlawka330Band2Box0120_35.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_35) (p:=(17/5:ℚ)) (caps:=![⟨(1719832309/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1719832309/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_36 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(3/32:ℚ),(7/64:ℚ)⟩,⟨(19984521648207/20000000000000:ℚ),(291779/50000000:ℚ),(82857/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_36_valid : cap_relativeHlawka330Band2Box0120_36.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_36) (p:=(17/5:ℚ)) (caps:=![⟨(5399100661/10000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(5399100661/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(3196703377/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_37 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(7/64:ℚ),(1/8:ℚ)⟩,⟨(312233368231/312500000000:ℚ),(124719/25000000:ℚ),(291779/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_37_valid : cap_relativeHlawka330Band2Box0120_37.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_37) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(5399100661/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_38 : RectangleCap := ⟨⟨(9/64:ℚ),(5/32:ℚ),(1/8:ℚ),(5/32:ℚ)⟩,⟨(9980447145043/10000000000000:ℚ),(1027177/100000000:ℚ),(906871/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_38_valid : cap_relativeHlawka330Band2Box0120_38.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_38) (p:=(17/5:ℚ)) (caps:=![⟨(6344284133/5000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(6344284133/5000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(18154658687/10000000000000:ℚ),(18154658687/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_39 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998847225193/2000000000000:ℚ),(249519/50000000:ℚ),(361969/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_39_valid : cap_relativeHlawka330Band2Box0120_39.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_39) (p:=(17/5:ℚ)) (caps:=![⟨(3196703377/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(3196703377/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_40 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(4974224554673/5000000000000:ℚ),(262219/10000000:ℚ),(1183333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_40_valid : cap_relativeHlawka330Band2Box0120_40.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_40) (p:=(17/5:ℚ)) (caps:=![⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_41 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(1242435647937/1250000000000:ℚ),(1900447/100000000:ℚ),(262219/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_41_valid : cap_relativeHlawka330Band2Box0120_41.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_41) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(33744603149/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_42 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9966382282601/10000000000000:ℚ),(237087/20000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_42_valid : cap_relativeHlawka330Band2Box0120_42.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_42) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0120_43 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1242435647937/1250000000000:ℚ),(262219/10000000:ℚ),(1900447/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0120_43_valid : cap_relativeHlawka330Band2Box0120_43.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0120_43) (p:=(17/5:ℚ)) (caps:=![⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0120 : ChartReplay 64 146 44 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n64 (by decide) (137/97:ℚ) 284450687764050918742265398446171918133972000265698219109758306580332658663678454394306267442160140818172951697742171537661167869329075821996492595466137202142049018630846332275790712665323334391001994533080069673645646876497705543889998581788075174514255688908279111000894480109902266582478930893237284486799303778990417428452751267660294831646128959063536275127380879339154569449489024794114439251961471574885512580355716860579715489047218184821134955914083921187324787412364108679847767433036356135774841527659290389744226206269371635392828120847706139153108933941051590869438185007039889038601419836338370059881499910261733882139520476378461768311925109546545425057114025445716562033329094122731408022007369325575536553406839535458003534419827580928680240262961818051418461917741534283359257603473446791803948196262645717149906276183799128259325677354400645059382804131068022518656331731405063716601773770296082313779605055650919545295644912861959349430496926001799974220893665407783213247085005548313987769225856362570819343920221513914263873695607819028237098285612915350936686793396497822995754905733307160832986293262791432390490459338676963206452289083750669923081443962062187113807959591840822166865110471474204684579246855619236094962790064109927969252313845862852841047878496804454422564410596302250880530542169992638194000808034311287415853023058987522023971788162925943352541465034426163995182537720547568957477388409953651013664471528270367857356208418322590598081128754224339937217226142630584276214137127515828704173611106373598237758245248349555106046069269982535483779732956723076444428054147257267528866609354615514727397626061315340313729515269457845273102608551566664724493089208740362887330499151965697333226400257877174394562752802887613162150950800538660707569506868356896048665035629605257103441499777088002692664931695461004090890730235210536808344570549468856165054877534630723865440447453894055289812803356749581100200796788463355114986466184582022832166577288528286310551368309107102550634062946933477757846970507241546694249408313695892443460638603229314285822282557887705431458918224136251977639367321232562832004925217063978839468872443279701586455820822233045271609970016991444760366284670826921207403578371108043750311384823698938155630098146506843612554191875865191084757344101948515494311386479615411925531021492419973684235865742840652871869015623038749781026399583776066563352345751849888506428711275731850403606674846479400084291786866785610027764906842754604546374058252969484537899135259960350677135063662518356455797969379337712999881936761440568448021104263145338181797401183167897548267366894127279169253277540270224866981301038417666035733518305350909732620816693213079751017720758957436524667121673714559722548331252103383502636201759087174477951251261920087551508708303761034540483242067195995562578351867085181920862888042221009700632834929726343358649296098276768966105244909073483658407731571738866953711505727445919636316748157888765561940945039637192039052615910723550335039141924254937377185035590624649572149242290153235738724509093606744463121033199408939345849942811786954488317218932806440615333580260821998653675593459207785287747218007577707783666868374998565290411451646454287797730015562468873185348220726007467838640986663195853316786576325560399540892771434775572372644916483262788650900903722953074637283255723137727936353171417762110195152945617334091211752347846142895698849612137649013276415971557470792110163113073784643413033478972118216729577706587762976549237924794053572902939381151727868368097937167637187586479936069901033485283660322413732852857019790971318367984553770941395171471277263428419040385409829312675566012123886812877002622638744622047637641518944131056618742499437974796730913799885456884783 j.val
  caps := ![cap_relativeHlawka330Band2Box0120_0,cap_relativeHlawka330Band2Box0120_1,cap_relativeHlawka330Band2Box0120_2,cap_relativeHlawka330Band2Box0120_3,cap_relativeHlawka330Band2Box0120_4,cap_relativeHlawka330Band2Box0120_5,cap_relativeHlawka330Band2Box0120_6,cap_relativeHlawka330Band2Box0120_7,cap_relativeHlawka330Band2Box0120_8,cap_relativeHlawka330Band2Box0120_9,cap_relativeHlawka330Band2Box0120_10,cap_relativeHlawka330Band2Box0120_11,cap_relativeHlawka330Band2Box0120_12,cap_relativeHlawka330Band2Box0120_13,cap_relativeHlawka330Band2Box0120_14,cap_relativeHlawka330Band2Box0120_15,cap_relativeHlawka330Band2Box0120_16,cap_relativeHlawka330Band2Box0120_17,cap_relativeHlawka330Band2Box0120_18,cap_relativeHlawka330Band2Box0120_19,cap_relativeHlawka330Band2Box0120_20,cap_relativeHlawka330Band2Box0120_21,cap_relativeHlawka330Band2Box0120_22,cap_relativeHlawka330Band2Box0120_23,cap_relativeHlawka330Band2Box0120_24,cap_relativeHlawka330Band2Box0120_25,cap_relativeHlawka330Band2Box0120_26,cap_relativeHlawka330Band2Box0120_27,cap_relativeHlawka330Band2Box0120_28,cap_relativeHlawka330Band2Box0120_29,cap_relativeHlawka330Band2Box0120_30,cap_relativeHlawka330Band2Box0120_31,cap_relativeHlawka330Band2Box0120_32,cap_relativeHlawka330Band2Box0120_33,cap_relativeHlawka330Band2Box0120_34,cap_relativeHlawka330Band2Box0120_35,cap_relativeHlawka330Band2Box0120_36,cap_relativeHlawka330Band2Box0120_37,cap_relativeHlawka330Band2Box0120_38,cap_relativeHlawka330Band2Box0120_39,cap_relativeHlawka330Band2Box0120_40,cap_relativeHlawka330Band2Box0120_41,cap_relativeHlawka330Band2Box0120_42,cap_relativeHlawka330Band2Box0120_43]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0120_0 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833297015852852088026453054542233053206132709877883033340634392860898982869274629870400943349687889557107906487656841607991459124467299573605992614193381996277688581590326990138536861317015018166285096531459413753666744388696606972051754187161856 (-110376643096021431/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_1 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3820294179333285552091610108725099865798362769960877222807775064823114592412809929563691866282223497519282555408129854101249576667813129841830901591493048535466333984471558467873490066729758577320117072404399300731907373663535696198616007409918082 (-44000893903869699/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_2 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833296781430469682053001242090484227231551634235629186545472891359839269396746515713844824757402056210446329281854238575440588692584239764331699108574547502979008262126329365366458166178781903937435643793876765842504990991661281689126668856656128 (-44150654068410267/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_3 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3820293944910903146161795411805543800481737459575780576948622225057649796164493950301935561393168210344355748239665193971114819725895121263107078530349874222577671592739605476200728662324627324963607467485098241778444807934133450526542667957870722 (-220004456598627037/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_4 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3831911188868862537942927871001130404926932776714252508426628728342869902665282456383777624786623081002005388572088512223339429912969164775812678897604499217975010954341181657765047063349603172535139822567633485768952937082986696540190005133771010 (-220673475599153361/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_5 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3831910876305685684509180903582889202923231550427365532176630525393669639996408656276619126867534827715272114912459083513281647126910280718510461198094678801020455440688452112310129705920240949483634583451151822776497788461088234429486692394533122 (-27584182374119661/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_6 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3825086762613055670894401919029694552545967909431943835330461828954941480497753792579554108916858307049701949223222111769095905314901447220304680027601363086218839349982235652284977605423929069865973078439798016458682817297548532487324603621634176 (-27535058690363171/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_7 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833260706430511236572173641978705406118348083728461239901718505583868541929037876152248095290989321374995350817686604319974261135685002232207902588688023364674517248645582027740537374326458146486319881715404396196068522532628886890352242794627330 (-44150239004158479/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_8 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833260602242785722824427480806716859835797945039327032879020507963495050906784339613260932534929178434965522641201075844821786237913411274475220333386080657217180115220866065666302359158800996458238605623214081995963509525952478327629890224324866 (-220751189231357913/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_9 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3823793506423184332817581956918291708432482067368517599820737581024578562350274120463690677523782101771312053111440978591443543683135945946024065095419585725674894138691701830339492506604215172556585841288817703248882154371194237628582643193835648 (-220205995282470189/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_10 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833296911665127125013748550301684407257498566142760967836712851493357052884489104444065911904235402380122505612457740634390651540710769711593804439900243740593407534575635258930541617637594669261461632392485709300900376030392317028900268326453504 (-110376639138047141/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_11 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3820309286553485524867795469782084759853496265023291944290308530083041102323794331402144260087078176769671990751397108955077298549916977806909473290000810629319871790244383040688173450118524815524325254255400456620795669462448135256403768733454466 (-44001068599262769/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_12 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832091668056383455830224659605699533265719724626220652061169983642600996651692151241733363185696534960755430815248370705657037700190935163393665435279664398246800411737089036340549606608540389974901894597779898414006165649335275754276601126650114 (-220683870091088257/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_13 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832690617243431166878777518314495273428519153709973209898850947115669491109626478437044973990890728663066867816447680114779251499196621700994182569906773126869430847183226770709237305536291138589370072025110441782057784989199388054909105468801280 (-44143672545075893/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_14 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832364926413475296691719265874036958945609189945354568602903768155619137828804351922225797653222223448593724830911601912736273584373878975401257383496636860400095332313046343688363651012723990116535220435876382619746825732675746581099358054711560 (-22069960610114649/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_15 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833501380076447993865819027321202013600089684907258043235275555193398165788006934241096775177393170269385254369150989974927988546982777714350046161874477548936312789005434206238334841959240082778258896697929810476817965507086609911200077755310209 (-11038252670543959/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_16 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833428500762451127317375336707468484944107989426650441950040618116352953893232532669563829987739180618818339191998394268326822164246319075765945964576578346314803535765252477414395521679136008152726579333639525618966677562976988742042977005473921 (-220760855468856273/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_17 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833571420274924006759212681845272750987172277606167809575421433299867362272369923327771032105445944017516127081640248888564281073804551895028285160826474145676000744565178362033057505035420977581816611521427541302776171903620162208045239790395523 (-110384542758497613/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_18 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832629771611731358658323939914000316068860514709461335912476930065491893738088434986992137677572448018372506372336490682607337825675349946116898512266891462956660189988369870009052629439324320226225238472733997226122531496907221147363006400778369 (-220714856186298947/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_19 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832772456701822436196699399950517954706184338980498476037251039149640789006774789003452922889850488975504065431770652322091666847272781409236569209394948847437588206332881035322613736370670364293016838474958811593370239909519815029110543191888003 (-110361537220241657/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_20 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833501380076447993865819027321202013634763432305159919381639502175272557643775710668967845035132126267969559376492403757901033494861716973430535846202896663735663464937712682026843496998969787642746836182759913683689060451034893913097599799033985 (-5519126364300461/1250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_21 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833428500762451127317375336707468484978781736824552318096404565098228802030405182736692443288986792979733766993238529274834439536817078769580006389624204891905451953316222449080472669901031659905740903699977219195815584143803037726942263697387649 (-110380429413004263/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_22 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833571472368786592816091517686951806356683131826697992613840745284565513904721361278844857196662161252992731394569000402709053734814535192831961499077605526362501427776644087168172301257685667559779631100357892321488095377267006209170598742777985 (-220769087661946191/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_23 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832629771611731358658323939914000316049597321710626964552896149651924440026868676404759272046106218671407711676357875232874235561595155811888986568585121368742316105252054534567214465672306924372607218575064080340058309865910034909248844897185921 (-220714859023272563/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_24 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832772456701822436196699399950517954686921145981664104677670258736073335295555030421220057258384259628539270735792037565525988113396302169612203301518280404959121612609485929288593758542985911690272830803069270696842416233124438994537437182980225 (-1103615386028469/250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_25 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832250892947900614979388305920496779668286243401884899674689076179705490766222669335009293273484016836075855137775503725074352581613227086142563737435642344165216362605318050792019791454074175276626308556634993020564010309852416316726870933074048 (-220693039284216159/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_26 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833501406123378639655180578544104068442257181492395301133542491951665055786743869820241827259394729731298678199581440238495433359292787353340315693555101991917329809075579054655024927185734840038057851344275329251630798448681264098970698915905667 (-44153010963988233/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_27 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833428500762451127317375336707468484978781736824552318096404565098228802030405182736692443288986792979733766993238529274834439536817078769579854342172596892945439128569420318750323482249182262976748120076364183351980556024108908369848106582196352 (-1379755364674173/312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_28 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833571420274924610788179681973172853815318427455664141161372372110502944300701523863418733919058994226192376160552592076535515287605351772643084535150503454156364222883758611357822918214031095232094358461658433565158304923483507034817244727672960 (-55192271747992777/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_29 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832629771611731358658323939914000316049597321710626964552896149651924440026868676404759272046106218671407711676357875232874235561595155811888986568585121369611779667178780064252347747825657477198935455671768829060570886404479700295664176457715840 (-220714857188114201/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_30 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832772456701822436196699399950517954686921145981664104677670258736073335295555030421220057258384259628539270735792037565525988113396302169612203301518280405828607211688310317347545887939663613795907844270955789342451728514089501199917003349307520 (-27590384689881313/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_31 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833545555672065604725628219006710052478424528794677812087821642981297619575924664107062666019958158543580841185066941817487065261992359937122967028858754820642244421894368954718892177918611225689288512966120442284203019221546066916107581834854672 (-13797975016732821/3125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_32 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833526515365228185509581809366577386728542745492871187263141475909477011166493336206568989351283666180613155122761383105271318457443008600214068597741809008166099854626747097037894769271155440049723150545703102555140678418723718278106942058987792 (-110383249414159713/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_33 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833565559715364462477457835058490329295214973155005133459668593547947579485574636324182726896221935963497701190306028965844422639373464576111116935106754367176393984190887137213042896436360721524209778777338202241544572977806201019298218778231063 (-13798046892812793/3125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_34 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833565585762295840914394383823582846986224640638381395012042787004187010509919752179739202828654798486573052224401198197223907288882146020576783887824849611701819124172149039783541308334830205966653935238115842322696321445917757274031762592694551 (-110384375293575177/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_35 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833491195726278578387794485026718090011845217975524333023841098711160733985112138322130263087233750310440122820342677758630614367003451154670368793951367511178258686731620803173841831750446716946338697214472589465659115179771061690102120709554455 (-441528930441578877/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_36 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833513778415783684119052213600506775335747054851823746777067324215139341740724439231840458447633493491439126628885981209847988449238596729251280294547279996462331690097788669104853747528954929316608397096266866566723183060152760909710178557296919 (-220765771433224071/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_37 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833579025978887114373649912079860398861167390775080852050454785557866627694074534055529534537137705083434869078741683355298901634559699773951850923747274169560501169705663955171212209158695726478106815958865738086933714022390586159227723685757207 (-110384763780490051/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_38 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833584313505956764056180180270662018280163226349091968861845463125426039563056819325072368654515680858160653335112666128049044252593994415127467471381499376790313398407996348450451381570121825827892567533737766008082411801258285664080852925481248 (-220769834568273809/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_39 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833375208740850481404478565234731792452193250498780276877456253561815971736899096734811168781667188832584528970602910869268918498640708384365913886699285388953319635054364850282532746906212557053225866242960901824777106283829620282046454261297282 (-220757787102802289/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_40 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833388492675853471738002037594651374338969548573737606774141186918441653665779934693237759581800981170812756218618187594809942027198480503455285628669941340655351154191466810108151390355916130626274454162225051617445898774682531943207412289052800 (-220758552079216571/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_41 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833524822314687853788512783965624201482388860438297516037714933572950908022228190879789998328155227153874916639003058242857943968509922538307280332238787018145018098882076989252258216389175458094822439305215509364766654742133176741483537466065175 (-8830656120354243/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_42 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833569076051099788123518934421512211247278734268641249209409873641495715401526173787267664399189695901994568588240385328356431425511161552535274865670472567367621137580277958771672550661957580597105465706536912320901484394657645276840728938873111 (-55192238503633623/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_43 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832126753272950915140842544660875658633203014979103906137228325013847903500344337142898654753831079103258242428255200738430062956915098934717522835268029042934865945228462111745380442653217697829375451250039610116674430484724539724142447377109122 (-220685889722374351/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_44 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832195855781897907905352351482982695657325709120089381855175513020190742622354983556177674481158473458869974975997832456601671204446894617723866959396449172920109560919344652177806339252109168302502927934916782289901954733324839410644324691435648 (-44137973932035939/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_45 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833403287332876527534343516778867892780150704787689631236989591600511037396787442031367185074891252188931501863869005091341019445569465557453901422782906590930869885403139737172992440422339895220191907808371688721585473419375212856919130507772176 (-11037970069730913/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_46 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833544878451849710689944681131733698404842750538110974012855818852289399469983282760401948783277291528915785762010638963914429626652928219941670643255764208227445618461905512411107674060763301981594811974350147066795540321200519505283860965818640 (-110383780310130677/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_47 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830197040314847489797162035886103993268670765968213306342431761836916799104979168294149987535748056484100574949211753301982337887873174481846287250372690925772329503101232321689492045832812354981268801614532248860240446633609495906915653353144576 (-22057476223891209/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_48 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830788045187824591892934497436740274103539912184045252043808935698888987405658151409482530548434360728898655524798744775062676964393991923191841437358747684413477230242713338851596612717298586762164168433800862921364547280980022560295270345015552 (-220608801521367193/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_49 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3828083436021213209698914889069131235616641286257042116486169789073286626232261852631657686359811946915418593070172962477783875106943322831100165245131088751279264803149487032159638533417255784224938104839641137310636322751676825232389193960059010 (-220453044229393059/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_50 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833562616412118699103628698640811079137655150746304313629173803530267937613906014315120317115601507560875048721709114821395364360899463266856738607754514289129776418099350237683973053247264007798731160356329052573645597764860615527467184563880192 (-55192145388375279/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_51 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830637051126623484941833914483722426030289177346624961115774143391250034087795512648034941663332972003227193887266059997937928713142667072368453503333352918557036693238408073516792173234065405491989763284787430921407998831093547675727005023142144 (-220600102390529717/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_52 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3828083175551899425330503762815972997276140377191930840078627473067625588341878351765205952011462416493848854672367888450742678298048726163606636042834674160919572009748446836263497557230380606825366869314197712294187157451611530190066276431687810 (-220453026019072641/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_53 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3832541602749015085657420986351021848040271911993171201941184450979019581794895118555029177549099669640508496649703340931296518232971656840055119169040115035714949031874475517427789603430039911471574037517450546488420632287607732339591770634145920 (-44141956228754211/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_54 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833552067404910218948703360413812429387287982820247681227229291416637181198441835353118396031149414251836102620641460393254983618386759054680454130490758400077913235611084956700539811790531291485721002897013776620972042124418046043803844179591426 (-6898999138511371/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_55 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833542377946437148982284231075340948559612337189103437911537703777741140108218963739470249199082330421420035726781014346849766185956105476657706465917450298489088700800611577915637726472912881430851968908045387629981351197943896785646707960905984 (-220767416933932329/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_56 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830768431848496229307994388515497252830890286052211702469814614460559418671711909918215880768504159558331225144119162697866273788204435051738918676255616380922776347376576615067084379603195493071294140426355985481545890340689604604276361154461952 (-1378797919274937/312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_57 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833542377946437148982261096752991210845729968689234972727454901373370346222600385096109442197240781456036566483422752896713666654769318098957455713783718695752971529501235932981557245498102830284249988119781360015546038676677947747486357903573248 (-110383707137861469/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_58 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830768431848496229307994388515497252830890286052211702754967153061946619836785135274484088574330941264487969355634687297952568968539938014106995554771201032939706178165815505473867098769342929870356854087017383865364936928097260263747145417818368 (-55151917638935017/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_59 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3830584905170004137878591249657790831443928564542890257650186012736901461765344614515164093637725606273917565369299101395640485630358768991212732144521148196439126181673495855138103210381427704252059539784521989418952079187198235642480869487415426 (-44119419381277869/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0120_60 : ReplayLeaf 146 44 := (decodeReplayLeaf 16 3833087051539010842342482972907824915317482295882900767147044363672050408995629840625759381429292522202456359371005649588614505759720956918720113250695862302210075896200971886748150605562359228560196955354036156959561643060495172180553565698318464 (-110370595884276617/25000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0120 : ChartTree 146 44 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0120_0)
              (.leaf leaf_relativeHlawka330Band2Box0120_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0120_2)
              (.leaf leaf_relativeHlawka330Band2Box0120_3)))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0120_4)
            (.leaf leaf_relativeHlawka330Band2Box0120_5)))
        (.leaf leaf_relativeHlawka330Band2Box0120_6))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0120_7)
          (.leaf leaf_relativeHlawka330Band2Box0120_8))
        (.leaf leaf_relativeHlawka330Band2Box0120_9)))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0120_10)
              (.leaf leaf_relativeHlawka330Band2Box0120_11))
            (.leaf leaf_relativeHlawka330Band2Box0120_12))
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band2Box0120_13)
                    (.split 0 false
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band2Box0120_14)
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka330Band2Box0120_15)
                                (.split 1 true
                                  (.leaf leaf_relativeHlawka330Band2Box0120_16)
                                  (.leaf leaf_relativeHlawka330Band2Box0120_17)))
                              (.leaf leaf_relativeHlawka330Band2Box0120_18))
                            (.leaf leaf_relativeHlawka330Band2Box0120_19))
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka330Band2Box0120_20)
                                (.split 1 true
                                  (.leaf leaf_relativeHlawka330Band2Box0120_21)
                                  (.leaf leaf_relativeHlawka330Band2Box0120_22)))
                              (.leaf leaf_relativeHlawka330Band2Box0120_23))
                            (.leaf leaf_relativeHlawka330Band2Box0120_24))))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band2Box0120_25)
                        (.split 0 true
                          (.split 2 false
                            (.split 2 true
                              (.split 1 true
                                (.leaf leaf_relativeHlawka330Band2Box0120_26)
                                (.split 1 false
                                  (.leaf leaf_relativeHlawka330Band2Box0120_27)
                                  (.leaf leaf_relativeHlawka330Band2Box0120_28)))
                              (.leaf leaf_relativeHlawka330Band2Box0120_29))
                            (.leaf leaf_relativeHlawka330Band2Box0120_30))
                          (.split 2 false
                            (.split 2 true
                              (.split 1 false
                                (.leaf leaf_relativeHlawka330Band2Box0120_31)
                                (.split 1 true
                                  (.leaf leaf_relativeHlawka330Band2Box0120_32)
                                  (.split 0 false
                                    (.split 0 true
                                      (.split 2 false
                                        (.split 1 false
                                          (.split 1 true
                                            (.split 2 true
                                              (.leaf leaf_relativeHlawka330Band2Box0120_33)
                                              (.leaf leaf_relativeHlawka330Band2Box0120_34))
                                            (.leaf leaf_relativeHlawka330Band2Box0120_35))
                                          (.leaf leaf_relativeHlawka330Band2Box0120_36))
                                        (.split 1 true
                                          (.split 2 true
                                            (.leaf leaf_relativeHlawka330Band2Box0120_37)
                                            (.split 1 false
                                              (.split 0 false
                                                (.split 0 true
                                                  (.leaf leaf_relativeHlawka330Band2Box0120_38)
                                                  (.leaf leaf_relativeHlawka330Band2Box0120_39))
                                                (.leaf leaf_relativeHlawka330Band2Box0120_40))
                                              (.leaf leaf_relativeHlawka330Band2Box0120_41)))
                                          (.leaf leaf_relativeHlawka330Band2Box0120_42)))
                                      (.leaf leaf_relativeHlawka330Band2Box0120_43))
                                    (.leaf leaf_relativeHlawka330Band2Box0120_44))))
                              (.leaf leaf_relativeHlawka330Band2Box0120_45))
                            (.leaf leaf_relativeHlawka330Band2Box0120_46))))))
                  (.leaf leaf_relativeHlawka330Band2Box0120_47))
                (.leaf leaf_relativeHlawka330Band2Box0120_48))
              (.leaf leaf_relativeHlawka330Band2Box0120_49))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0120_50)
                (.leaf leaf_relativeHlawka330Band2Box0120_51))
              (.leaf leaf_relativeHlawka330Band2Box0120_52))))
        (.leaf leaf_relativeHlawka330Band2Box0120_53))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0120_54)
          (.split 0 true
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0120_55)
                (.leaf leaf_relativeHlawka330Band2Box0120_56))
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0120_57)
                (.leaf leaf_relativeHlawka330Band2Box0120_58)))
            (.leaf leaf_relativeHlawka330Band2Box0120_59)))
        (.leaf leaf_relativeHlawka330Band2Box0120_60)))

private def supportIndex_relativeHlawka330Band2Box0120 {n : ℕ} (start : ℕ) (h : start+n≤146)
    (j : Fin n) : Fin 146 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0120_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0120.support (supportIndex_relativeHlawka330Band2Box0120 0 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0120_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0120.support (supportIndex_relativeHlawka330Band2Box0120 64 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0120_through146 : ∀ j : Fin 18, ((model_relativeHlawka330Band2Box0120.support (supportIndex_relativeHlawka330Band2Box0120 128 (by decide) j)).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0120 : ∀ j, ((model_relativeHlawka330Band2Box0120.support j).witness).Valid supportGridRelative137d40n64 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0120 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0120_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0120 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0120_through128 a
    rwa [hEq] at hValid
  by_cases ht146 : j.val<146
  · let a : Fin 18 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0120 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0120_through146 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0120_0_valid : leaf_relativeHlawka330Band2Box0120_0.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0120_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_1_valid : leaf_relativeHlawka330Band2Box0120_1.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_2_valid : leaf_relativeHlawka330Band2Box0120_2.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0120_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_3_valid : leaf_relativeHlawka330Band2Box0120_3.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_4_valid : leaf_relativeHlawka330Band2Box0120_4.Valid model_relativeHlawka330Band2Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0120_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_5_valid : leaf_relativeHlawka330Band2Box0120_5.Valid model_relativeHlawka330Band2Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_6_valid : leaf_relativeHlawka330Band2Box0120_6.Valid model_relativeHlawka330Band2Box0120 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_7_valid : leaf_relativeHlawka330Band2Box0120_7.Valid model_relativeHlawka330Band2Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_8_valid : leaf_relativeHlawka330Band2Box0120_8.Valid model_relativeHlawka330Band2Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0120_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_9_valid : leaf_relativeHlawka330Band2Box0120_9.Valid model_relativeHlawka330Band2Box0120 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_10_valid : leaf_relativeHlawka330Band2Box0120_10.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0120_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_11_valid : leaf_relativeHlawka330Band2Box0120_11.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_12_valid : leaf_relativeHlawka330Band2Box0120_12.Valid model_relativeHlawka330Band2Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0120_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_13_valid : leaf_relativeHlawka330Band2Box0120_13.Valid model_relativeHlawka330Band2Box0120 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_14_valid : leaf_relativeHlawka330Band2Box0120_14.Valid model_relativeHlawka330Band2Box0120 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_15_valid : leaf_relativeHlawka330Band2Box0120_15.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_16_valid : leaf_relativeHlawka330Band2Box0120_16.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_17_valid : leaf_relativeHlawka330Band2Box0120_17.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0120_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_18_valid : leaf_relativeHlawka330Band2Box0120_18.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_19_valid : leaf_relativeHlawka330Band2Box0120_19.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_20_valid : leaf_relativeHlawka330Band2Box0120_20.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_21_valid : leaf_relativeHlawka330Band2Box0120_21.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_22_valid : leaf_relativeHlawka330Band2Box0120_22.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0120_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_23_valid : leaf_relativeHlawka330Band2Box0120_23.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_23 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_24_valid : leaf_relativeHlawka330Band2Box0120_24.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_24 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_25_valid : leaf_relativeHlawka330Band2Box0120_25.Valid model_relativeHlawka330Band2Box0120 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_25 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_26_valid : leaf_relativeHlawka330Band2Box0120_26.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_26 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_27_valid : leaf_relativeHlawka330Band2Box0120_27.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_27 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_28_valid : leaf_relativeHlawka330Band2Box0120_28.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0120_28 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_29_valid : leaf_relativeHlawka330Band2Box0120_29.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_29 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_30_valid : leaf_relativeHlawka330Band2Box0120_30.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_30 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_31_valid : leaf_relativeHlawka330Band2Box0120_31.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0120_31 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_32_valid : leaf_relativeHlawka330Band2Box0120_32.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0120_32 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_33_valid : leaf_relativeHlawka330Band2Box0120_33.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0120_33 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_34_valid : leaf_relativeHlawka330Band2Box0120_34.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_34 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_35_valid : leaf_relativeHlawka330Band2Box0120_35.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0120_35 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_36_valid : leaf_relativeHlawka330Band2Box0120_36.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0120_36 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_37_valid : leaf_relativeHlawka330Band2Box0120_37.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0120_37 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_38_valid : leaf_relativeHlawka330Band2Box0120_38.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0120_38 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_39_valid : leaf_relativeHlawka330Band2Box0120_39.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_39 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_40_valid : leaf_relativeHlawka330Band2Box0120_40.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_40 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_41_valid : leaf_relativeHlawka330Band2Box0120_41.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0120_41 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_42_valid : leaf_relativeHlawka330Band2Box0120_42.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0120_42 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_43_valid : leaf_relativeHlawka330Band2Box0120_43.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_43 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_44_valid : leaf_relativeHlawka330Band2Box0120_44.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_44 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_45_valid : leaf_relativeHlawka330Band2Box0120_45.Valid model_relativeHlawka330Band2Box0120 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_45 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_46_valid : leaf_relativeHlawka330Band2Box0120_46.Valid model_relativeHlawka330Band2Box0120 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_46 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_47_valid : leaf_relativeHlawka330Band2Box0120_47.Valid model_relativeHlawka330Band2Box0120 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_47 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_48_valid : leaf_relativeHlawka330Band2Box0120_48.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0120_48 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_49_valid : leaf_relativeHlawka330Band2Box0120_49.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_49 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_50_valid : leaf_relativeHlawka330Band2Box0120_50.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0120_50 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_51_valid : leaf_relativeHlawka330Band2Box0120_51.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_51 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_52_valid : leaf_relativeHlawka330Band2Box0120_52.Valid model_relativeHlawka330Band2Box0120 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_52 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_53_valid : leaf_relativeHlawka330Band2Box0120_53.Valid model_relativeHlawka330Band2Box0120 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_53 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_54_valid : leaf_relativeHlawka330Band2Box0120_54.Valid model_relativeHlawka330Band2Box0120 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0120_54 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_55_valid : leaf_relativeHlawka330Band2Box0120_55.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0120_55 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_56_valid : leaf_relativeHlawka330Band2Box0120_56.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_56 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_57_valid : leaf_relativeHlawka330Band2Box0120_57.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0120_57 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_58_valid : leaf_relativeHlawka330Band2Box0120_58.Valid model_relativeHlawka330Band2Box0120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0120_58 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_59_valid : leaf_relativeHlawka330Band2Box0120_59.Valid model_relativeHlawka330Band2Box0120 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0120_59 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0120_60_valid : leaf_relativeHlawka330Band2Box0120_60.Valid model_relativeHlawka330Band2Box0120 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0120_60 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0120 : tree_relativeHlawka330Band2Box0120.Valid model_relativeHlawka330Band2Box0120 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_0_valid,leaf_relativeHlawka330Band2Box0120_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0120_2_valid,leaf_relativeHlawka330Band2Box0120_3_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0120_4_valid,leaf_relativeHlawka330Band2Box0120_5_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_6_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0120_7_valid,leaf_relativeHlawka330Band2Box0120_8_valid⟩,leaf_relativeHlawka330Band2Box0120_9_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_10_valid,leaf_relativeHlawka330Band2Box0120_11_valid⟩,leaf_relativeHlawka330Band2Box0120_12_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_13_valid,⟨⟨leaf_relativeHlawka330Band2Box0120_14_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_15_valid,⟨leaf_relativeHlawka330Band2Box0120_16_valid,leaf_relativeHlawka330Band2Box0120_17_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_18_valid⟩,leaf_relativeHlawka330Band2Box0120_19_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0120_20_valid,⟨leaf_relativeHlawka330Band2Box0120_21_valid,leaf_relativeHlawka330Band2Box0120_22_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_23_valid⟩,leaf_relativeHlawka330Band2Box0120_24_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0120_25_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_26_valid,⟨leaf_relativeHlawka330Band2Box0120_27_valid,leaf_relativeHlawka330Band2Box0120_28_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_29_valid⟩,leaf_relativeHlawka330Band2Box0120_30_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0120_31_valid,⟨leaf_relativeHlawka330Band2Box0120_32_valid,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0120_33_valid,leaf_relativeHlawka330Band2Box0120_34_valid⟩,leaf_relativeHlawka330Band2Box0120_35_valid⟩,leaf_relativeHlawka330Band2Box0120_36_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0120_37_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0120_38_valid,leaf_relativeHlawka330Band2Box0120_39_valid⟩,leaf_relativeHlawka330Band2Box0120_40_valid⟩,leaf_relativeHlawka330Band2Box0120_41_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_42_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_43_valid⟩,leaf_relativeHlawka330Band2Box0120_44_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0120_45_valid⟩,leaf_relativeHlawka330Band2Box0120_46_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0120_47_valid⟩,leaf_relativeHlawka330Band2Box0120_48_valid⟩,leaf_relativeHlawka330Band2Box0120_49_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0120_50_valid,leaf_relativeHlawka330Band2Box0120_51_valid⟩,leaf_relativeHlawka330Band2Box0120_52_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0120_53_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0120_54_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0120_55_valid,leaf_relativeHlawka330Band2Box0120_56_valid⟩,⟨leaf_relativeHlawka330Band2Box0120_57_valid,leaf_relativeHlawka330Band2Box0120_58_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_59_valid⟩⟩,leaf_relativeHlawka330Band2Box0120_60_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0120 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0120.orders model_relativeHlawka330Band2Box0120.signs := by
    simpa only [model_relativeHlawka330Band2Box0120,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0120.orders model_relativeHlawka330Band2Box0120.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0120.orders model_relativeHlawka330Band2Box0120.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0120.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0120_0_valid
    · exact cap_relativeHlawka330Band2Box0120_1_valid
    · exact cap_relativeHlawka330Band2Box0120_2_valid
    · exact cap_relativeHlawka330Band2Box0120_3_valid
    · exact cap_relativeHlawka330Band2Box0120_4_valid
    · exact cap_relativeHlawka330Band2Box0120_5_valid
    · exact cap_relativeHlawka330Band2Box0120_6_valid
    · exact cap_relativeHlawka330Band2Box0120_7_valid
    · exact cap_relativeHlawka330Band2Box0120_8_valid
    · exact cap_relativeHlawka330Band2Box0120_9_valid
    · exact cap_relativeHlawka330Band2Box0120_10_valid
    · exact cap_relativeHlawka330Band2Box0120_11_valid
    · exact cap_relativeHlawka330Band2Box0120_12_valid
    · exact cap_relativeHlawka330Band2Box0120_13_valid
    · exact cap_relativeHlawka330Band2Box0120_14_valid
    · exact cap_relativeHlawka330Band2Box0120_15_valid
    · exact cap_relativeHlawka330Band2Box0120_16_valid
    · exact cap_relativeHlawka330Band2Box0120_17_valid
    · exact cap_relativeHlawka330Band2Box0120_18_valid
    · exact cap_relativeHlawka330Band2Box0120_19_valid
    · exact cap_relativeHlawka330Band2Box0120_20_valid
    · exact cap_relativeHlawka330Band2Box0120_21_valid
    · exact cap_relativeHlawka330Band2Box0120_22_valid
    · exact cap_relativeHlawka330Band2Box0120_23_valid
    · exact cap_relativeHlawka330Band2Box0120_24_valid
    · exact cap_relativeHlawka330Band2Box0120_25_valid
    · exact cap_relativeHlawka330Band2Box0120_26_valid
    · exact cap_relativeHlawka330Band2Box0120_27_valid
    · exact cap_relativeHlawka330Band2Box0120_28_valid
    · exact cap_relativeHlawka330Band2Box0120_29_valid
    · exact cap_relativeHlawka330Band2Box0120_30_valid
    · exact cap_relativeHlawka330Band2Box0120_31_valid
    · exact cap_relativeHlawka330Band2Box0120_32_valid
    · exact cap_relativeHlawka330Band2Box0120_33_valid
    · exact cap_relativeHlawka330Band2Box0120_34_valid
    · exact cap_relativeHlawka330Band2Box0120_35_valid
    · exact cap_relativeHlawka330Band2Box0120_36_valid
    · exact cap_relativeHlawka330Band2Box0120_37_valid
    · exact cap_relativeHlawka330Band2Box0120_38_valid
    · exact cap_relativeHlawka330Band2Box0120_39_valid
    · exact cap_relativeHlawka330Band2Box0120_40_valid
    · exact cap_relativeHlawka330Band2Box0120_41_valid
    · exact cap_relativeHlawka330Band2Box0120_42_valid
    · exact cap_relativeHlawka330Band2Box0120_43_valid
  have hExtra : model_relativeHlawka330Band2Box0120.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0120.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0120,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0120.signs i (model_relativeHlawka330Band2Box0120.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0120 p (17/5 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n64,support_relativeHlawka330Band2Box0120,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0120 valid_relativeHlawka330Band2Box0120
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0120 p ha hb X h he ht

#print axioms solution
