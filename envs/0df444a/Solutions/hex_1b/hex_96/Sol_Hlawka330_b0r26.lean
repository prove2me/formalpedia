-- Prove2me | solution 1 for Hlawka330.b0r26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:09:37.26246+00:00
-- url     : https://prove2.me/submissions/e59e933f-9c6d-4df7-a646-3942e8bf02a4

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

def gridExponentsRelative53d16n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112097540340, 10112097540343), (10224571486363, 10224571486366), (10337420191945, 10337420191948),
  (10450642030698, 10450642030701), (10564235395580, 10564235395583), (10678198698519, 10678198698522), (10792530370054, 10792530370057),
  (10907228858977, 10907228858980), (11022292631987, 11022292631990), (11137720173358, 11137720173361), (11253509984606, 11253509984609),
  (11369660584175, 11369660584178), (11486170507124, 11486170507127), (11603038304822, 11603038304825), (11720262544657, 11720262544660),
  (11837841809744, 11837841809747), (11955774698646, 11955774698649), (12074059825099, 12074059825102), (12192695817746, 12192695817749),
  (12311681319877, 12311681319880), (12431014989171, 12431014989174), (12550695497451, 12550695497454), (12670721530440, 12670721530443),
  (12791091787525, 12791091787528), (12911804981526, 12911804981529), (13032859838468, 13032859838471), (13154255097365, 13154255097368),
  (13275989510000, 13275989510003), (13398061840716, 13398061840719), (13520470866213, 13520470866216), (13643215375342, 13643215375345),
  (13766294168913, 13766294168916), (13889706059499, 13889706059502), (14013449871254, 14013449871257), (14137524439721, 14137524439724),
  (14261928611658, 14261928611661), (14386661244862, 14386661244865), (14511721207994, 14511721207997), (14637107380415, 14637107380418),
  (14762818652018, 14762818652021), (14888853923065, 14888853923068), (15015212104035, 15015212104038), (15141892115466, 15141892115469),
  (15268892887804, 15268892887807), (15396213361253, 15396213361256), (15523852485636, 15523852485639), (15651809220246, 15651809220249),
  (15780082533711, 15780082533714), (15908671403856, 15908671403859), (16037574817571, 16037574817574), (16166791770676, 16166791770679),
  (16296321267801, 16296321267804), (16426162322250, 16426162322253), (16556313955884, 16556313955887), (16686775199002, 16686775199005),
  (16817545090215, 16817545090218), (16948622676336, 16948622676339), (17080007012265, 17080007012268), (17211697160876, 17211697160879),
  (17343692192907, 17343692192910), (17475991186854, 17475991186857), (17608593228866, 17608593228869), (17741497412638, 17741497412641),
  (17874702839314, 17874702839317), (18008208617382, 18008208617385), (18142013862583, 18142013862586), (18276117697808, 18276117697811),
  (18410519253008, 18410519253011), (18545217665102, 18545217665105), (18680212077880, 18680212077883), (18815501641923, 18815501641926),
  (18951085514506, 18951085514509), (19086962859520, 19086962859523), (19223132847383, 19223132847386), (19359594654955, 19359594654958),
  (19496347465463, 19496347465466), (19633390468414, 19633390468417), (19770722859520, 19770722859523), (19908343840622, 19908343840625),
  (20046252619609, 20046252619612), (20184448410345, 20184448410348), (20322930432601, 20322930432604), (20461697911974, 20461697911977),
  (20600750079821, 20600750079824), (20740086173189, 20740086173192), (20879705434747, 20879705434750), (21019607112715, 21019607112718),
  (21159790460800, 21159790460803), (21300254738132, 21300254738135), (21440999209197, 21440999209200), (21582023143776, 21582023143779),
  (21723325816882, 21723325816885), (21864906508697, 21864906508700), (22006764504516, 22006764504519), (22148899094686, 22148899094689),
  (22291309574545, 22291309574548), (22433995244368, 22433995244371), (22576955409311, 22576955409314), (22720189379353, 22720189379356),
  (22863696469243, 22863696469246), (23007475998445, 23007475998448), (23151527291088, 23151527291091), (23295849675908, 23295849675911),
  (23440442486204, 23440442486207), (23585305059784, 23585305059787), (23730436738912, 23730436738915), (23875836870266, 23875836870269),
  (24021504804884, 24021504804887), (24167439898118, 24167439898121), (24313641509590, 24313641509593), (24460109003142, 24460109003145),
  (24606841746792, 24606841746795), (24753839112691, 24753839112694), (24901100477077, 24901100477080), (25048625220231, 25048625220234),
  (25196412726437, 25196412726440), (25344462383938, 25344462383941), (25492773584892, 25492773584895), (25641345725337, 25641345725340),
  (25790178205146, 25790178205149), (25939270427990, 25939270427993), (26088621801294, 26088621801297), (26238231736206, 26238231736209),
  (26388099647552, 26388099647555), (26538224953803, 26538224953806), (26688607077034, 26688607077037), (26839245442893, 26839245442896),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative53d16n128[i.val]!⟩

theorem supportGridValidRelative53d16n128 : supportGridRelative53d16n128.Valid (53/37:ℚ) (53/37:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1059/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2329991970603/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (200889309749/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12329991970603/10000000000000 : ℝ) ^ (1059/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12329991970603/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1059/320:ℚ)) ⟨12329991970603, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2787421289719/2000000000000 : ℝ) ^ (1059/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2787421289719/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1059/320:ℚ)) ⟨2787421289719, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1059/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(466922179/388300000:ℚ),(1722458349/776600000:ℚ),(22401/31250:ℚ),(2329991970603/10000000000000:ℚ),(200889309749/1250000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0260_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000181/10000000000000:ℚ),(25029/50000000:ℚ),(124021/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_0_valid : cap_relativeHlawka330Band0Box0260_0.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_0) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(1035417337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1035417337/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124021/50000000:ℚ),(124021/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_1_valid : cap_relativeHlawka330Band0Box0260_1.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_1) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998762600211/5000000000000:ℚ),(223013/50000000:ℚ),(31003/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_2_valid : cap_relativeHlawka330Band0Box0260_2.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_2) (p:=(1059/320:ℚ)) (caps:=![⟨(1035417337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1035417337/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987780974567/5000000000000:ℚ),(49573/20000000:ℚ),(1101543/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_3_valid : cap_relativeHlawka330Band0Box0260_3.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_3) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5087772933/500000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5087772933/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987780974567/5000000000000:ℚ),(1101543/50000000:ℚ),(49573/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_4_valid : cap_relativeHlawka330Band0Box0260_4.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_4) (p:=(1059/320:ℚ)) (caps:=![⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(124021/50000000:ℚ),(306391/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_5_valid : cap_relativeHlawka330Band0Box0260_5.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_5) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5087772933/500000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5087772933/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(306391/25000000:ℚ),(124021/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_6_valid : cap_relativeHlawka330Band0Box0260_6.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_6) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975561952019/10000000000000:ℚ),(1101543/50000000:ℚ),(1224691/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_7_valid : cap_relativeHlawka330Band0Box0260_7.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_7) (p:=(1059/320:ℚ)) (caps:=![⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5087772933/500000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5087772933/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975561952019/10000000000000:ℚ),(1224691/100000000:ℚ),(1101543/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_8_valid : cap_relativeHlawka330Band0Box0260_8.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_8) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5087772933/500000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5087772933/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0260_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(306391/25000000:ℚ),(306391/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0260_9_valid : cap_relativeHlawka330Band0Box0260_9.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0260_9) (p:=(1059/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5087772933/500000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5087772933/500000000000:ℚ),(5087772933/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0260 : ChartReplay 128 70 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 907796848914997695897735944949194321897566460024141323698418551640436154412024797145976881197263975726838329343632603490798610482723873803599411081460806549008698290343363625937523883461309217175937027448046878478317739042771197054374052641395430368981182841142514364833249872005044476515654600062898411789469101505271049831861528917380740480015205044337711490426854928638223283786335199585769093610266594345034410020265296500889032867070794625180560774086698284833235257539798329126550375009208080810958438408031620994485754383823794920724606713185579516975281728709313685964130083401881054867595638782188784865617931000639313382665494820061919721168665251369622651735864593232789432447086774129137530548406605435022410826882994395632076413559455589464967044951250648589681445035278300979144028016245545782415398175729537541261194213866271634526539078773799736699992080584526111085718915324533085475257832447724585384443081275202323931831147806762186417154351525565919691514848374570545354521831363206562246905035342850645435949041909665753556806281256241934249500283254670843348004182327394053555398521134555305269476017128552228276460880287641744900369616234292313862833974333452170717201596946739628123829964256319160686790173265728921727762304831141166400772560672618617588142189591465749649037589170303389535606614313410500478481325236615834431757869277929216772841879822293254907174689168685830560628281315305200957377747256822000046937733992553283354578318232083425386755404819830476914819814461503270478744431841206193822817772695754900251984161160475156801992182708630470381819944108152701858460130954130183817411499378701691967277430553560254838906578440945021665976939415814284743214001995204333871574743615681259732513390086583655292214847775924145301594054418211496401899333716749056771370613400332 j.val
  caps := ![cap_relativeHlawka330Band0Box0260_0,cap_relativeHlawka330Band0Box0260_1,cap_relativeHlawka330Band0Box0260_2,cap_relativeHlawka330Band0Box0260_3,cap_relativeHlawka330Band0Box0260_4,cap_relativeHlawka330Band0Box0260_5,cap_relativeHlawka330Band0Box0260_6,cap_relativeHlawka330Band0Box0260_7,cap_relativeHlawka330Band0Box0260_8,cap_relativeHlawka330Band0Box0260_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0260_0 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659421090093135568651851898016053585802660969900451778858702246472947014149951549230408668750821924238542137401788630325139437332218021386340644748335577291960810550768240730737166504779070488592323728234331768395999785345130315530640147700613249 (-4091518240708730070765657/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_1 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659257385129422323259575493188685414530909565839000864418098035677563639334206744976511153733373078440281156585693379836607642500248651203129515559312839259292253422553624780548564421871547429667120880902340000298871335361401341084717111536718082 (-8182670341461664203966171/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_2 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659412025761016551778817963483256950641958025095245178089878615343188426403523238736608595192035009255785002218176938471443070824715738302002623828861155487886233491216369807362135521156967692442741503259371623399881581652949032768951010218414338 (-4091508063835213056828627/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_3 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3653202880118229950808488859489489089620144471141150224859046680242833317062247021718797453912721714086472311616678440878933264942022598444370649056162678085434154472573319462045329122634306005644275173083986260242410275332371166648327830125875457 (-1633826306384621776146339/388300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_4 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659429998143667074859879701334354146070272295436611718594270000567355346612736249068634998181466597903029610140806666066981153689053706659992635127918808850409174172916925434864501196170632685670572812886176953548388038449200045909445054946021633 (-255720509417122039114761/60671875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_5 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659441849497444151900445490183735329954422143631977602320517441171302610448490826310866478199367121126345285253045960016509682156401147272640322776868503470907662308951945510770611013867820162971967840565887345363334772723216948927337053971083392 (-511442696404691680901397/121343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_6 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3657924902260895345704992230820011970732915409206762527438015496676781643566046673539507018508055191174195131717206242264267531159858206521709018180657934119400130504169624622741017804186638600328818401560276900913638061526676153432309392786526470 (-8179690775057325107767797/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_7 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3659329535129340994814158462202866433375615672563882848478498583103161414374006478386058976516795316519201133935574088755669880561693554674457765552742212840132367325336333208128230420947009823253254789170158261807159870518025646567928145112928518 (-8182831708866969324067797/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_8 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3658256115040304150566303173163427664153787285440366592103021257404757299700880558737255412516435172809055912439878729921880665373190646956558156477674144892642519513001174154559623947967403685249900758728402094461109846320659359665099877135581314 (-8180431346027736617917797/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_9 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3656902482063497645703884088511735427225510648645037370564846189176071287677704596798911050660934399339982605078524833853065289446492103257084960468887780138405697378619495493727712949845391711341559613369747479361074068137469286617234198730080386 (-4088702214421757024809089/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_10 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3655111416921122887248355144087693533705128522758802718406887153820920318200581245810898275042283487724657189989755733125534926049542605561209102149565541490859110516082057803619611384707740620253380270758007753477963017535732221866642909498523778 (-4086699638387761838586483/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0260_11 : ReplayLeaf 70 10 := (decodeReplayLeaf 16 3654727042354770780083043700585214697295902613636386594027886628865393613539445958393155513815574751838332329862000484883044425719693620114836620106322131813838953112646987488256634957610925399829186202049847357678650342244934783123977316307869826 (-408626990324908405708857/97075000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0260 : ChartTree 70 10 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0260_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0260_1)
                  (.leaf leaf_relativeHlawka330Band0Box0260_2)))
              (.leaf leaf_relativeHlawka330Band0Box0260_3))
            (.leaf leaf_relativeHlawka330Band0Box0260_4))
          (.leaf leaf_relativeHlawka330Band0Box0260_5))
        (.leaf leaf_relativeHlawka330Band0Box0260_6))
      (.leaf leaf_relativeHlawka330Band0Box0260_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0260_8)
          (.leaf leaf_relativeHlawka330Band0Box0260_9))
        (.leaf leaf_relativeHlawka330Band0Box0260_10))
      (.leaf leaf_relativeHlawka330Band0Box0260_11))

private def supportIndex_relativeHlawka330Band0Box0260 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0260_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0260.support (supportIndex_relativeHlawka330Band0Box0260 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0260_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band0Box0260.support (supportIndex_relativeHlawka330Band0Box0260 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0260 : ∀ j, ((model_relativeHlawka330Band0Box0260.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0260 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0260_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0260 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0260_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0260_0_valid : leaf_relativeHlawka330Band0Box0260_0.Valid model_relativeHlawka330Band0Box0260 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0260_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_1_valid : leaf_relativeHlawka330Band0Box0260_1.Valid model_relativeHlawka330Band0Box0260 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0260_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_2_valid : leaf_relativeHlawka330Band0Box0260_2.Valid model_relativeHlawka330Band0Box0260 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0260_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_3_valid : leaf_relativeHlawka330Band0Box0260_3.Valid model_relativeHlawka330Band0Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0260_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_4_valid : leaf_relativeHlawka330Band0Box0260_4.Valid model_relativeHlawka330Band0Box0260 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0260_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_5_valid : leaf_relativeHlawka330Band0Box0260_5.Valid model_relativeHlawka330Band0Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0260_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_6_valid : leaf_relativeHlawka330Band0Box0260_6.Valid model_relativeHlawka330Band0Box0260 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0260_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_7_valid : leaf_relativeHlawka330Band0Box0260_7.Valid model_relativeHlawka330Band0Box0260 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0260_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_8_valid : leaf_relativeHlawka330Band0Box0260_8.Valid model_relativeHlawka330Band0Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0260_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_9_valid : leaf_relativeHlawka330Band0Box0260_9.Valid model_relativeHlawka330Band0Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0260_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_10_valid : leaf_relativeHlawka330Band0Box0260_10.Valid model_relativeHlawka330Band0Box0260 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0260_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0260_11_valid : leaf_relativeHlawka330Band0Box0260_11.Valid model_relativeHlawka330Band0Box0260 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0260) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0260_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0260 : tree_relativeHlawka330Band0Box0260.Valid model_relativeHlawka330Band0Box0260 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0260_0_valid,⟨leaf_relativeHlawka330Band0Box0260_1_valid,leaf_relativeHlawka330Band0Box0260_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0260_3_valid⟩,leaf_relativeHlawka330Band0Box0260_4_valid⟩,leaf_relativeHlawka330Band0Box0260_5_valid⟩,leaf_relativeHlawka330Band0Box0260_6_valid⟩,leaf_relativeHlawka330Band0Box0260_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0260_8_valid,leaf_relativeHlawka330Band0Box0260_9_valid⟩,leaf_relativeHlawka330Band0Box0260_10_valid⟩,leaf_relativeHlawka330Band0Box0260_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0260 (p : ℝ) (hpa : (1059/320 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (466922179/388300000 : ℝ) (1722458349/776600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0260.orders model_relativeHlawka330Band0Box0260.signs := by
    simpa only [model_relativeHlawka330Band0Box0260,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0260.orders model_relativeHlawka330Band0Box0260.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0260.orders model_relativeHlawka330Band0Box0260.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0260.caps j).Valid (1059/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0260_0_valid
    · exact cap_relativeHlawka330Band0Box0260_1_valid
    · exact cap_relativeHlawka330Band0Box0260_2_valid
    · exact cap_relativeHlawka330Band0Box0260_3_valid
    · exact cap_relativeHlawka330Band0Box0260_4_valid
    · exact cap_relativeHlawka330Band0Box0260_5_valid
    · exact cap_relativeHlawka330Band0Box0260_6_valid
    · exact cap_relativeHlawka330Band0Box0260_7_valid
    · exact cap_relativeHlawka330Band0Box0260_8_valid
    · exact cap_relativeHlawka330Band0Box0260_9_valid
  have hExtra : model_relativeHlawka330Band0Box0260.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0260.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0260,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0260.signs i (model_relativeHlawka330Band0Box0260.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0260 p (1059/320 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0260,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0260 valid_relativeHlawka330Band0Box0260
private def cap_relativeHlawka330Band0Box0261_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997525202759/10000000000000:ℚ),(223013/50000000:ℚ),(25027/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0261_3_valid : cap_relativeHlawka330Band0Box0261_3.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0261_3) (p:=(1059/320:ℚ)) (caps:=![⟨(1035417337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1035417337/10000000000000:ℚ),(1035417337/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1035417337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0261_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995050777759/10000000000000:ℚ),(222997/50000000:ℚ),(222997/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0261_4_valid : cap_relativeHlawka330Band0Box0261_4.Valid (1059/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0261_4) (p:=(1059/320:ℚ)) (caps:=![⟨(1035417337/10000000000000:ℚ),(1035417337/10000000000000:ℚ)⟩,⟨(1035417337/10000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(1035417337/10000000000000:ℚ)⟩,⟨(5132235527/5000000000000:ℚ),(5132235527/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0261 : ChartReplay 128 167 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n128 (by decide) (53/37:ℚ) 576266983039371593454620701486750316849788703678039404072812597027153509091872756169944056511616635987394774631873503685008779836387484273358178988132672205204226620480878134496355815161739988584487112567392833001472094206987311181749823833166381222855843441325276330996707684997240830325186929202135899044873923991083192871118831833557116614281350840246343208312242080875237535000272198993454394576968736108980683309553943813793452334506510123727820275624500277607862481307875123011158296099131606344884634793444769939968602848504112731395045424107531704617929222151194809299343958878929017844356590980808968378959333338011084770029788219653469956805208848007344000678001835722209449478589881923141910432411948690173089753096483935495720487393637261412934222641800329172354638889963827280767632311305574079141429545947351147963358312069202643296968148915993642605744629285500783575181112148923174203416444708611802848697017061142519287088066219527648675302212400783954276190742541255337797349326587260576118345931412761353436188271720886970284822255449282722864204990442469040582705013836573490891399287868687951427388512907741824981272831001787305667826666626459881446850313842486794597683261718698253284896263647235921935259618948257818964140302541147254987092830485789406619354058708194202932842102369492740237151392671165574514316993038180201734093024258532580597975126556132650014895683562699356612579399701623608869531255621203748074935656876012910793279413916456229845104525798893804283918241381192165943517252624405356237407456838555799744685315939906898117862320093533621422887982001458497293093012286258035314257443216660117547627915820147152619862418873667586035779305166024654788781717565881415962958370673645748593905938779130851330552156000104694458789177522585302977763778554998063818231007919056330937535574454576849068798876400897691232815553087453340023066136408722516194939994856948129177550080482547103537114666674442241462289182677773779080272478557630893845892762674586837526339337112621882029067063219767706481120597735166668897433385470703226068562564685237612740683149158209276844047137071754185949369883174078927649953963189109934201635041126074844471016547591241959670182752409922531924847204678832157095399424965056773703001539774901252472899248218974011616051539097988092684599172441825489911026383897324158025078349664835255403089035334525613171389400313851055172736340213773676526051211611006768245138071944348874851847984210026211921233921303084968024136034142440749829315928917998728162045917333757074137134302274635655859452198846166599792878412291971712782124268454246160514841964429344504014569978360542531141663456199780845154238160106607755604301457031601718493028248593671046737231123330172910395492849462293050686737076532599374745835179181447707753268889702392046119057890633840553079402829698602174006924637358491092836794956703575239588591190844853599518408608919206771482543267200910118547478284187293707143352033390966777602923179016460638973136130462736280666287399630006455362415682096525255277309935845306543179449855517247191523030277803886448563231747028507851214788677964524254962154702949374494820049074189859278326821552367870159515623745016083769142994611280180250396003801282382784865817655522872802348330020365750520095117369941539073554825305835589434914308375048610576823956592171855062305030584825254509686536603027010710769386977652721309537694240392744716678810815923362340127841005279294065922949663251575177173193979897921090699468084720504627569150641005152101759825394663859399293721433690583053543697288536227747308585204848459272562923994039630588182304213704867647448257518102036736124785222404486419419418998114747775085553287731157195976147790536527029250942849791172788030409392934094063390980725984450969844184194286052139465799083741944393066641809586324317352927575059792569628764585122739509766419624180188818674314834219468147029448195765315695631413775379951707519328879129346804676864237965439523533615116753887606517043489670273398903540676591271902318879211443568703984298457870889754467451087356523660982269249446444896639458468022352866363670973946896647210627616100207748313175229756192784865162706034814655310978666115057819857514191858528157527438349932760669713579379844926572936627684549684344368998631249144280927046718131497647040586 j.val
  caps := ![cap_relativeHlawka330Band0Box0260_1,cap_relativeHlawka330Band0Box0260_0,cap_relativeHlawka330Band0Box0260_2,cap_relativeHlawka330Band0Box0261_3,cap_relativeHlawka330Band0Box0261_4,cap_relativeHlawka330Band0Box0260_4,cap_relativeHlawka330Band0Box0260_6,cap_relativeHlawka330Band0Box0260_8,cap_relativeHlawka330Band0Box0260_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0261_0 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659202868902047625468747601000627929898756067747293177723117583897420714719362071424653280533802043509895582872705448567252900981328126646532311589891064894177206192472063520191087990174315570034515958147870938794679228088417188930349918706405632 (-8182548588264811959090231/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_1 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659447189118376998915746333377134474438835506771472121642175593412704802924466638106699594320469927249160367946142755309902282206031118905292731953575972386259135505444897987848593505922136765970707953103842397217382636378128051347570689776226560 (-163661896877898405903/38830000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_2 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659336750129332291192871469703692127996418235310483105139755784872582831610323782941801929867226188988066141988055699466262421659300384703834079777882661034524456835574134403717866582409860356557521730544575264754597917725639864009254486980432001 (-327313912283978680268937/77660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_3 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659468443414381606305824543703789569394353460318141113559370190169587597828905101199086570648488654083797298164864009153507505733200300989950858724287892393020358369992786050251392484489619697828887188766747278199461719495083259004600440511959171 (-8183142435823629384987171/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_4 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659429164641862880398756578466742169501808304181738393509356034253057614131418876571430753797485580860963973798238038325212053199495568414464269720055108089416719465933221888905192206725079398539736663836166269724105457321482784286876703809016068 (-4091527253737949936772663/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_5 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659443985345817711979480462775380279965397947372254124544731190901575617154066490354143723176938205967354694322941126592050596977574879031625143833431762418197648390050428504613421609605149150939010313585873028888254833178542936182243936188698884 (-8183087663567403543067989/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_6 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659445782584082577311729762514517305270142252328676678697857615334022813707076847368021099592580676990210540264964640616888233078888476169336720993033743875625163626183320225396914878289667857912605687491297374231272693908769225580989270187774212 (-8183091636191067533547663/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_7 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659448543558808557718761297054521451375061431237382816696858921745464385583724681038636085682821380189097590723064392758494551925951619539332344006053013488008254263703726821004046246268102199250860198842448702528421106057612780443306785851248900 (-8183097789212599445842989/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_8 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3658034090997233880578919872994041852921125030474390158456580129147269576450921437009733838702291945249330331881654373820893748069850060816175486631202381228642633897655654608754345357785723145316984371106926406790913457069740117693879724390945024 (-2044983719607496192447653/485375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_9 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3658981496032262425716658214542360172758627641746305699577269132574869375936797023150102728800181144531593840983641672034245376302782792743710781283155695805565185770304482662964945938346874347764663673508198411487265045537348260483576428424110209 (-8182053487283678518507209/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_10 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659359775616670757529657096296994450158857396316181000835363121091389719891124592083649362192201479212377442612226672335760862869450869505137260238388172520751818281422105861727525897605722059429328496887119174658740733113708184087940698006819074 (-4091449771802105765452773/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_11 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3657789692640110093288988935840334810088742130171236559793130071237333873305221061650037635381614202296149567391843222782728852563695843652057933736434057714117351450176579297951456285795836384289072778953803739776826680796504709208273729223594240 (-4089694217152882419374787/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_12 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3658943936357214253220276066165145999488198059970252966150891494105576626589844693506579491406144491786142635469603759286916528132819850726956465299176529652971915996935999859539705508109528624850455702548443544219625164419348595679295403305078913 (-2045492356272077957724573/485375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_13 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659348575436178737463340584659662784610952092253605899138864957139226909942712626385284438996245237790989784107952536290465686892206806396467433030297507142795244895644117334939386963869740891993378466300868065224956085559737438268200271218675970 (-4091437157180724016252773/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_14 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659351180129315788712407484007517616359919935827557350653358305100872171702056049601399162041073133057146230388487756206466910498416190785027723896098214573431980720064545878810012137992635754568781324617650535499559541895540344737877564344701184 (-4091440097942303060595519/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_15 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3658520361159138267344869436067762201846223962093446024742317913856326152469193953335225066135375622449899930810190868014014602649641886453980845788201033244173218757400286818423413625269173285394259253825365375953519937291306254610584242842239104 (-255656943519267296314761/60671875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_16 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3657918364481119406525767702004178841594354733309884707730532196500838739232297004754261439788547862873714258355343653456572854225491577770652511325549323924954355360139713788592672917140480808053111442766820365683731362479760308814573523258544256 (-4089838068547097940120519/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_17 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659427237168941397914539858069110725101484472632969404403310077031116440372208075009477740955131698593865819822082759865757718950160096759762038021691408977176196077657982741716440800182598470997133828105127714304953377714205343479717328456085632 (-4091525101623272011020519/970750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_18 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659386447674402969755006957625704093064106392399272578487238951183268555131548227486933299518059645084491006779235514502766304359185145111513684925769950854809268499508126896080271212104381325432996739832333386306699589047290989662023528149414018 (-8182958888528090142967797/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_19 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3658862930400627780781520555492621409934678645931735602455627289986759912038793200426467520285516212703848226885310193145586929435697776021079657686309190334775185271808986474210349974303877185503356621614304016326709623276260193693633209777492098 (-409089413178949606041357/97075000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_20 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659395017114826182329257020508239726790764677783786570194113485351529402331968257582939527110332011819088137974748208358433396549110123939028114391837369490187781282405023567516431237962284964444035499036942665123488706722008834808975492032434438 (-8182978070963623175167797/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_21 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3654796848130864755655543459200844845330622446917038024915799294137063209115689948906395355596079090752796358581184503064697988373156813998383923360970940135145681445832252541770478910727492788650514092559922042140073850855029822779356937318310018 (-8172695971714715501886483/1941500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0261_22 : ReplayLeaf 167 9 := (decodeReplayLeaf 16 3659427185075078155955349147186517123457260235869698642422441677356916691393759106704227627954431031475770499661276476028678388258660840916025224915641456795983754556071945939898054182303804226484357327752296868693763629247108926231375412220334344 (-8183050031826765297517797/1941500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0261 : ChartTree 167 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0261_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band0Box0261_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0261_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band0Box0261_3)
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0261_4)
                          (.leaf leaf_relativeHlawka330Band0Box0261_5))
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0261_6)
                          (.leaf leaf_relativeHlawka330Band0Box0261_7)))))))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0261_8)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0261_9)
                  (.leaf leaf_relativeHlawka330Band0Box0261_10))))
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0261_11)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0261_12)
                  (.leaf leaf_relativeHlawka330Band0Box0261_13)))
              (.leaf leaf_relativeHlawka330Band0Box0261_14)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0261_15)
              (.leaf leaf_relativeHlawka330Band0Box0261_16))
            (.leaf leaf_relativeHlawka330Band0Box0261_17)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0261_18)
          (.leaf leaf_relativeHlawka330Band0Box0261_19)))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0261_20)
        (.leaf leaf_relativeHlawka330Band0Box0261_21)))
    (.leaf leaf_relativeHlawka330Band0Box0261_22)

private def supportIndex_relativeHlawka330Band0Box0261 {n : ℕ} (start : ℕ) (h : start+n≤167)
    (j : Fin n) : Fin 167 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0261_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0261.support (supportIndex_relativeHlawka330Band0Box0261 0 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0261_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0261.support (supportIndex_relativeHlawka330Band0Box0261 64 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0261_through167 : ∀ j : Fin 39, ((model_relativeHlawka330Band0Box0261.support (supportIndex_relativeHlawka330Band0Box0261 128 (by decide) j)).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0261 : ∀ j, ((model_relativeHlawka330Band0Box0261.support j).witness).Valid supportGridRelative53d16n128 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0261 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0261_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0261 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0261_through128 a
    rwa [hEq] at hValid
  by_cases ht167 : j.val<167
  · let a : Fin 39 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0261 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0261_through167 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0261_0_valid : leaf_relativeHlawka330Band0Box0261_0.Valid model_relativeHlawka330Band0Box0261 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0261_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_1_valid : leaf_relativeHlawka330Band0Box0261_1.Valid model_relativeHlawka330Band0Box0261 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0261_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_2_valid : leaf_relativeHlawka330Band0Box0261_2.Valid model_relativeHlawka330Band0Box0261 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0261_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_3_valid : leaf_relativeHlawka330Band0Box0261_3.Valid model_relativeHlawka330Band0Box0261 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0261_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_4_valid : leaf_relativeHlawka330Band0Box0261_4.Valid model_relativeHlawka330Band0Box0261 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0261_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_5_valid : leaf_relativeHlawka330Band0Box0261_5.Valid model_relativeHlawka330Band0Box0261 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0261_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_6_valid : leaf_relativeHlawka330Band0Box0261_6.Valid model_relativeHlawka330Band0Box0261 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0261_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_7_valid : leaf_relativeHlawka330Band0Box0261_7.Valid model_relativeHlawka330Band0Box0261 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0261_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_8_valid : leaf_relativeHlawka330Band0Box0261_8.Valid model_relativeHlawka330Band0Box0261 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0261_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_9_valid : leaf_relativeHlawka330Band0Box0261_9.Valid model_relativeHlawka330Band0Box0261 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0261_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_10_valid : leaf_relativeHlawka330Band0Box0261_10.Valid model_relativeHlawka330Band0Box0261 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0261_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_11_valid : leaf_relativeHlawka330Band0Box0261_11.Valid model_relativeHlawka330Band0Box0261 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0261_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_12_valid : leaf_relativeHlawka330Band0Box0261_12.Valid model_relativeHlawka330Band0Box0261 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0261_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_13_valid : leaf_relativeHlawka330Band0Box0261_13.Valid model_relativeHlawka330Band0Box0261 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0261_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_14_valid : leaf_relativeHlawka330Band0Box0261_14.Valid model_relativeHlawka330Band0Box0261 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0261_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_15_valid : leaf_relativeHlawka330Band0Box0261_15.Valid model_relativeHlawka330Band0Box0261 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0261_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_16_valid : leaf_relativeHlawka330Band0Box0261_16.Valid model_relativeHlawka330Band0Box0261 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0261_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_17_valid : leaf_relativeHlawka330Band0Box0261_17.Valid model_relativeHlawka330Band0Box0261 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0261_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_18_valid : leaf_relativeHlawka330Band0Box0261_18.Valid model_relativeHlawka330Band0Box0261 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0261_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_19_valid : leaf_relativeHlawka330Band0Box0261_19.Valid model_relativeHlawka330Band0Box0261 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0261_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_20_valid : leaf_relativeHlawka330Band0Box0261_20.Valid model_relativeHlawka330Band0Box0261 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band0Box0261_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_21_valid : leaf_relativeHlawka330Band0Box0261_21.Valid model_relativeHlawka330Band0Box0261 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0261_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0261_22_valid : leaf_relativeHlawka330Band0Box0261_22.Valid model_relativeHlawka330Band0Box0261 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0261) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0261_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0261 : tree_relativeHlawka330Band0Box0261.Valid model_relativeHlawka330Band0Box0261 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0261_0_valid,⟨leaf_relativeHlawka330Band0Box0261_1_valid,⟨leaf_relativeHlawka330Band0Box0261_2_valid,⟨leaf_relativeHlawka330Band0Box0261_3_valid,⟨⟨leaf_relativeHlawka330Band0Box0261_4_valid,leaf_relativeHlawka330Band0Box0261_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0261_6_valid,leaf_relativeHlawka330Band0Box0261_7_valid⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0261_8_valid,⟨leaf_relativeHlawka330Band0Box0261_9_valid,leaf_relativeHlawka330Band0Box0261_10_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0261_11_valid,⟨leaf_relativeHlawka330Band0Box0261_12_valid,leaf_relativeHlawka330Band0Box0261_13_valid⟩⟩,leaf_relativeHlawka330Band0Box0261_14_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0261_15_valid,leaf_relativeHlawka330Band0Box0261_16_valid⟩,leaf_relativeHlawka330Band0Box0261_17_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0261_18_valid,leaf_relativeHlawka330Band0Box0261_19_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0261_20_valid,leaf_relativeHlawka330Band0Box0261_21_valid⟩⟩,leaf_relativeHlawka330Band0Box0261_22_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0261 (p : ℝ) (hpa : (1059/320 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (466922179/388300000 : ℝ) (1722458349/776600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0261.orders model_relativeHlawka330Band0Box0261.signs := by
    simpa only [model_relativeHlawka330Band0Box0261,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0261.orders model_relativeHlawka330Band0Box0261.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0261.orders model_relativeHlawka330Band0Box0261.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0261.caps j).Valid (1059/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0260_1_valid
    · exact cap_relativeHlawka330Band0Box0260_0_valid
    · exact cap_relativeHlawka330Band0Box0260_2_valid
    · exact cap_relativeHlawka330Band0Box0261_3_valid
    · exact cap_relativeHlawka330Band0Box0261_4_valid
    · exact cap_relativeHlawka330Band0Box0260_4_valid
    · exact cap_relativeHlawka330Band0Box0260_6_valid
    · exact cap_relativeHlawka330Band0Box0260_8_valid
    · exact cap_relativeHlawka330Band0Box0260_9_valid
  have hExtra : model_relativeHlawka330Band0Box0261.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0261.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0261,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0261.signs i (model_relativeHlawka330Band0Box0261.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0261 p (1059/320 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n128,support_relativeHlawka330Band0Box0261,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0261 valid_relativeHlawka330Band0Box0261
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1059/320 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (466922179/388300000 : ℝ) (1722458349/776600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0260 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0261 p ha hb X h he ht

#print axioms solution
