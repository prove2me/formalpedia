-- Prove2me | solution 1 for Hlawka330.b3r86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:10:36.548133+00:00
-- url     : https://prove2.me/submissions/8714652b-2067-483e-85b4-b52651e63952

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

def gridExponentsRelative447d128n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219630148520, 10219630148523), (10440620340520, 10440620340523), (10662958199268, 10662958199271),
  (10886631644287, 10886631644290), (11111628879995, 11111628879998), (11337938384946, 11337938384949), (11565548901621, 11565548901624),
  (11794449426733, 11794449426736), (12024629202034, 12024629202037), (12256077705558, 12256077705561), (12488784643302, 12488784643305),
  (12722739941310, 12722739941313), (12957933738117, 12957933738120), (13194356377570, 13194356377573), (13431998401960, 13431998401963),
  (13670850545481, 13670850545484), (13910903727979, 13910903727982), (14152149048978, 14152149048981), (14394577781976, 14394577781979),
  (14638181368979, 14638181368982), (14882951415277, 14882951415280), (15128879684441, 15128879684444), (15375958093525, 15375958093528),
  (15624178708473, 15624178708476), (15873533739709, 15873533739712), (16124015537913, 16124015537916), (16375616589957, 16375616589960),
  (16628329515008, 16628329515011), (16882147060784, 16882147060787), (17137062099953, 17137062099956), (17393067626669, 17393067626672),
  (17650156753247, 17650156753250), (17908322706948, 17908322706951), (18167558826904, 18167558826907), (18427858561135, 18427858561138),
  (18689215463691, 18689215463694), (18951623191891, 18951623191894), (19215075503654, 19215075503657), (19479566254939, 19479566254942),
  (19745089397261, 19745089397264), (20011638975299, 20011638975302), (20279209124587, 20279209124590), (20547794069283, 20547794069286),
  (20817388120011, 20817388120014), (21087985671775, 21087985671778), (21359581201945, 21359581201948), (21632169268309, 21632169268312),
  (21905744507185, 21905744507188), (22180301631593, 22180301631596), (22455835429494, 22455835429497), (22732340762072, 22732340762075),
  (23009812562080, 23009812562083), (23288245832235, 23288245832238), (23567635643656, 23567635643659), (23847977134361, 23847977134364),
  (24129265507799, 24129265507802), (24411496031432, 24411496031435), (24694664035360, 24694664035363), (24978764910980, 24978764910983),
  (25263794109695, 25263794109698), (25549747141646, 25549747141649), (25836619574496, 25836619574499), (26124407032240, 26124407032243),
  (26413105194047, 26413105194050)
]

def supportGridRelative447d128n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative447d128n64[i.val]!⟩

theorem supportGridValidRelative447d128n64 : supportGridRelative447d128n64.Valid (447/319:ℚ) (447/319:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1117/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (13728888333/62500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (751151355003/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (76228888333/62500000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(76228888333/62500000000:ℚ)) (y:=(2:ℚ)) (p:=(1117/320:ℚ)) ⟨76228888333, 62500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6849462421643/5000000000000 : ℝ) ^ (1117/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6849462421643/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1117/320:ℚ)) ⟨6849462421643, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1117/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9780684923/7707300000:ℚ),(13480141587/6422750000:ℚ),(727283/1000000:ℚ),(13728888333/62500000000:ℚ),(751151355003/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0860_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(32267/20000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_0_valid : cap_relativeHlawka330Band3Box0860_0.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_0) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(28713/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_1_valid : cap_relativeHlawka330Band3Box0860_1.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_1) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998342217993/10000000000000:ℚ),(146979/50000000:ℚ),(10083/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_2_valid : cap_relativeHlawka330Band3Box0860_2.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_2) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998342217593/10000000000000:ℚ),(146979/50000000:ℚ),(3589/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_3_valid : cap_relativeHlawka330Band3Box0860_3.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_3) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312396393427/312500000000:ℚ),(58789/20000000:ℚ),(58789/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_4_valid : cap_relativeHlawka330Band3Box0860_4.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_4) (p:=(1117/320:ℚ)) (caps:=![⟨(626424429/10000000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(626424429/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(626424429/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(80627/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_5_valid : cap_relativeHlawka330Band3Box0860_5.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_5) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(80627/50000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_6_valid : cap_relativeHlawka330Band3Box0860_6.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_6) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000751/2500000000000:ℚ),(904417/100000000:ℚ),(32267/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_7_valid : cap_relativeHlawka330Band3Box0860_7.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_7) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9962865493771/10000000000000:ℚ),(65867/4000000:ℚ),(65867/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_8_valid : cap_relativeHlawka330Band3Box0860_8.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_8) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(823749/50000000:ℚ),(180793/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_9_valid : cap_relativeHlawka330Band3Box0860_9.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_9) (p:=(1117/320:ℚ)) (caps:=![⟨(1760319593/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1760319593/2500000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981422971127/10000000000000:ℚ),(180793/20000000:ℚ),(823749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_10_valid : cap_relativeHlawka330Band3Box0860_10.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_10) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1760319593/2500000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0860_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(904417/100000000:ℚ),(904417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0860_11_valid : cap_relativeHlawka330Band3Box0860_11.Valid (1117/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0860_11) (p:=(1117/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79146979011/10000000000000:ℚ),(79146979011/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0860 : ChartReplay 64 149 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative447d128n64 (by decide) (447/319:ℚ) 137170943036960696388160326851926603939076168668654168857169327296833423885114677228595640584564625476050436174783015093461248326472264153386500649086867395940407878761532924948465796912750465937964905671326354995123204226713994111097846985789853064229253953121847814959513390443274880998992177664840511539762427293511445326281345010803926717153795659020338884168098594779710592778403450247196071926784300521616380087373048671066821938022206931292939810819448260818056758428747620533787460427065803995889194980687630367600868977044404990378551695767800113253493507671298817056039129024375998115549042104282432678418398187859330122876522999666491419368776971691916579727640001925236202658370589831954428494143982970833436393265094662456625590099924875934666595922580564888751172743830197791182142636496376395080642221909147191602871113653019293416040191674658665660213357612666950174573680508411752996339062740678442682422869677416567362937699983537725764680303722878429709596639084977337541991227308945469247295813295474801004822865827346193502357508670035096769820517600764765930150715777544485637343287346895284683570934225154863811869138622121497972558151809299056688691387351015595237050165733280646967964180372283320011810082640390795517936553109714069231831542319777401287318166908861469620552936461346964944676311482854317801642112286682432344700599031837501765809855130598975610297493138291789718447305033898396845528889299961038167578230174767440824404474085811166919216376445595390015894771771723184091757111080840238926183778851053947150651346141284632113128111565504348683919223637694019690835362239350849257688370293093844794105387824883635836673537404621868143573318332462726058345565922579310815203851149788567765344352516831185635995585042886862869948096350980314622122320365469042865451869616408950049313363792394998499046620025220325443129960359905809850413804112100113516131938961907173973536882216613042475247402026633469514275873196364454717733306386804064546032450342839406118214009114693202537107249281963127223293021289096939657989993392668144218768016408790099538847009332685147560234892026254592134161436985790510663206619129493399796845806461463854289304588567851513314042016730313160323628593593147376686725861767972675805579301283515357549114918441650420595254351957732373986008864037722259308123314652557753321653204256971259834520011447783005278370878814733273975406347886119804717969434382232560441446482045792082329036839995316357190449730098591952943208561763910412471159680551137636610024582496096309159548473504173060333588833855945840885168158812038005369931870993619477928524928124390412208033211955276548382988749902458054649021041922925601147569835037949941985880320163689041729557219727000114957435058105844488962871459624551379744963336217571624075203236471408665937931436806677413732020334158722995990252196731618637592678123665183580293615301181711634929641051949118571491754576143644005109489248450516579310804220658954072623657870499352523925004275037342764610487446718947602360187896972949938461934803164170950837661368923203260892316925540937717156701669110843691166106048773432615683340256125302996417455191918256653031449627248152463942754630409477831982579644515028341546865643200363760837680434686367492633187756484390868121889511075116515905699318559196514506187390206896032318333336028366236482301423111868528573916589108719056088524227331001961791804161141266334583593620760420042742695604502790669520701755838848842389549123300336852926261778945765233724764092846505375876155465381938818148367716622311831379570433987791948811877533496292402139703416579226527190669607882707673346416778662076147268300181529816383944035050280215133814078585108528303508262555184539076209217785924750383361321342238141070488602609502673139798225474044311355488938809838254446867949536955658105039830439046326969428941755 j.val
  caps := ![cap_relativeHlawka330Band3Box0860_0,cap_relativeHlawka330Band3Box0860_1,cap_relativeHlawka330Band3Box0860_2,cap_relativeHlawka330Band3Box0860_3,cap_relativeHlawka330Band3Box0860_4,cap_relativeHlawka330Band3Box0860_5,cap_relativeHlawka330Band3Box0860_6,cap_relativeHlawka330Band3Box0860_7,cap_relativeHlawka330Band3Box0860_8,cap_relativeHlawka330Band3Box0860_9,cap_relativeHlawka330Band3Box0860_10,cap_relativeHlawka330Band3Box0860_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0860_0 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004439524539852572362340990665048584015497717873864042479635408102328529342906786117734253311191065192390057495756675054118940643737957553815003212680161539951558217977877799735903516898746749804724713346909740897279355225434265691679294565404928 (-7405722908994429454029921/1605687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_1 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004719893709210459438879357453638602883971874990165069003725236769692524728956593996721898049453239692883407299437154172746061939831169442951273727866534763047396758605595633888217102645659381570924268180639062153215836563523425190487528475742464 (-59249932775897209993251513/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_2 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005218770585901647983589996865148864774993429779029139210900693559653109888652198052298184187623705786002211072527309316207991540078384307277447259738941829967898031325432812881222036100499995955165968988985315475064572286059272864543416687284353 (-59257313681349037640971197/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_3 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005359241686825299478870664752843657606080426338003090035856940938518702035488186124822979639227358794183013349239380879705952500278185268863218680089170973622616496426622581008147615056141313021136461967984112898334144100486407963000617646067843 (-59259391537689942886878803/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_4 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4006055736631884842069535938402537800931837374982470859703103485771079911363189336106222645096887484285144965614580794281456257406278834059390553735632721493896426898649252995855223813235523345122825499555970447866824107091134093334337242992496900 (-59269696165984637748328803/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_5 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4006011378707747492245624718419619272027614453640746934577498792334801837608583364019682951960277555174324735760956094626894681510484816912568209202305005558291903466775739430620372530913319362614365910267958830197999774972531594755869281659146496 (-59269039993459189708089599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_6 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005997469646391052818516488367741378581675267733273367611216483506114590858482206214391569672110385719722142364092670224268605348351219229951990507344610889466512726882646942977604136302510331109660924944199127852869479913415744868215347173675264 (-59268833898323006140909283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_7 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005887082751209576211052546453541121633936333909867179180676700657700594399957195692380133238307212799118051969637326000550905973623727118548996001075699726762994599956994959344669260670554842479396036533428660310848740814032287461033334336147712 (-59267200785353750019209283/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_8 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005017167337032056139872946676340073522876448650035168602136141088770702625127979170602805921753419113074147621657631116224393187593815110588391598552459450270582280160414909078999613059191980830526471019813333078108629434519361697648769512763522 (-59254330768734630216990717/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_9 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004817725983467515528306291315312839301396339965634998356260008405024798861266128829332927161388868648886714777082940579099109134230788915978432349848647106559330675512009282490099986594821806608144426284389991455831413873200017788949404738371714 (-59251380089346468967290717/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_10 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005214629123812296633810810095503503674313552569051241653272154482001789695972789116650018433896757705287022460199847321137950665584443238313602193933488339981520043063466861789920983652873727964795088185066451308277863128935242354262288119861376 (-14814312942723742111067421/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_11 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004101956309188151724568460272965323043348962592164703242662282421984326379103910303169400120846189486708453067667490426425325958214393800085005009684473865699360330567240230257024496151788073372324929101897560378853258580225199119327678599921792 (-2369631609642787071329941/513820000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_12 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005001773600588053795670825198481314533989670117751675966029217814051980912564256297934815195728130077502142932857900701436492128113132936135253451883220402763293525576157082677614569953864409076949594239614691561586819145898727298429413873033344 (-29627051020828241313474441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_13 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4003725630244632622316791273441901070962033092702599117119156213795980865480675678003549618650267130183072777450228437301521583951031103131277396251982807079612360137736834988001637552069277937952940676882382728629941615406599464224484095564210304 (-14808805578655685069107579/3211375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_14 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005981737299838738568730782883493387391743453884803119535985448003879371011972312427684750055373332226280449923284467072658542482475078382970697298327382191562700666357034118458478744063797891110842794493217754305674058256386710369379502316232832 (-29634300321765327666624441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_15 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005999683635558655894780677438067269619746676058190831193998402070068490057116359061345626669757835135599345537885291790557382208296517774250300249649375532060079649604002742993308457073772132191697089943812266005139484448092568173394392823558272 (-1185377337881454313353/256910000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_16 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004720779304877422576151030317531311934578817420436164724812355503569726713388256241373400414204043591448745531386165419322933042411674614922199375116905855542464353051319422656118500193472682606940647775654295945006787596648939877397458370973952 (-59249945046433387604039599/12845500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_17 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4004741747084637234263295176613544398077885495762641758432355688433672548928023306732467801914578177611069130123306006774340447961851007143543223439692356014713434955734602046095500472732720019189720277301052300110085574995616708628887125399720197 (-29625127725587274990174441/6422750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_18 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4003954921381557501229835107126946026639439645640714929818609166096471766491516578019300727863732120791961386782855186009688836629344561905526264032053089882828873505790024513391787149461615396949788152711427201151433499115568705932741667247390850 (-14809653695995152657/3211375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_19 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 4005679723130505409723735324037285847450407936410775953929206629892231029354330580530364453352327437225962465935192989474108499971439366864995495555608636577639022474208677123634768672466190258845305796575924787849520709979659458443592581344678155 (-11852826537812452038963229/2569100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0860_20 : ReplayLeaf 149 12 := (decodeReplayLeaf 16 3997570375702869076909843332722858529039752993584900901953212679385353106821054922862983838970512586427207621913498658874323804969232776981827420702698862179574336434574025147120495355707999543528252398415656426513107090681551702181600650067202315 (-29572077437072205644334283/6422750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0860 : ChartTree 149 12 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0860_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0860_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0860_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0860_3)
                      (.leaf leaf_relativeHlawka330Band3Box0860_4)))))
              (.leaf leaf_relativeHlawka330Band3Box0860_5))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0860_6)
              (.leaf leaf_relativeHlawka330Band3Box0860_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0860_8)
            (.leaf leaf_relativeHlawka330Band3Box0860_9)))
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0860_10)
              (.leaf leaf_relativeHlawka330Band3Box0860_11))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0860_12)
              (.leaf leaf_relativeHlawka330Band3Box0860_13)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0860_14)
            (.leaf leaf_relativeHlawka330Band3Box0860_15))))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0860_16)
          (.leaf leaf_relativeHlawka330Band3Box0860_17))
        (.leaf leaf_relativeHlawka330Band3Box0860_18)))
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band3Box0860_19)
      (.leaf leaf_relativeHlawka330Band3Box0860_20))

private def supportIndex_relativeHlawka330Band3Box0860 {n : ℕ} (start : ℕ) (h : start+n≤149)
    (j : Fin n) : Fin 149 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0860_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0860.support (supportIndex_relativeHlawka330Band3Box0860 0 (by decide) j)).witness).Valid supportGridRelative447d128n64 (447/319:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0860_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0860.support (supportIndex_relativeHlawka330Band3Box0860 64 (by decide) j)).witness).Valid supportGridRelative447d128n64 (447/319:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0860_through149 : ∀ j : Fin 21, ((model_relativeHlawka330Band3Box0860.support (supportIndex_relativeHlawka330Band3Box0860 128 (by decide) j)).witness).Valid supportGridRelative447d128n64 (447/319:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0860 : ∀ j, ((model_relativeHlawka330Band3Box0860.support j).witness).Valid supportGridRelative447d128n64 (447/319:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0860 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0860_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0860 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0860_through128 a
    rwa [hEq] at hValid
  by_cases ht149 : j.val<149
  · let a : Fin 21 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0860 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0860_through149 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0860_0_valid : leaf_relativeHlawka330Band3Box0860_0.Valid model_relativeHlawka330Band3Box0860 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0860_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_1_valid : leaf_relativeHlawka330Band3Box0860_1.Valid model_relativeHlawka330Band3Box0860 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0860_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_2_valid : leaf_relativeHlawka330Band3Box0860_2.Valid model_relativeHlawka330Band3Box0860 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0860_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_3_valid : leaf_relativeHlawka330Band3Box0860_3.Valid model_relativeHlawka330Band3Box0860 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0860_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_4_valid : leaf_relativeHlawka330Band3Box0860_4.Valid model_relativeHlawka330Band3Box0860 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0860_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_5_valid : leaf_relativeHlawka330Band3Box0860_5.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0860_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_6_valid : leaf_relativeHlawka330Band3Box0860_6.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0860_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_7_valid : leaf_relativeHlawka330Band3Box0860_7.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0860_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_8_valid : leaf_relativeHlawka330Band3Box0860_8.Valid model_relativeHlawka330Band3Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0860_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_9_valid : leaf_relativeHlawka330Band3Box0860_9.Valid model_relativeHlawka330Band3Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0860_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_10_valid : leaf_relativeHlawka330Band3Box0860_10.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0860_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_11_valid : leaf_relativeHlawka330Band3Box0860_11.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0860_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_12_valid : leaf_relativeHlawka330Band3Box0860_12.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0860_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_13_valid : leaf_relativeHlawka330Band3Box0860_13.Valid model_relativeHlawka330Band3Box0860 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0860_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_14_valid : leaf_relativeHlawka330Band3Box0860_14.Valid model_relativeHlawka330Band3Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0860_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_15_valid : leaf_relativeHlawka330Band3Box0860_15.Valid model_relativeHlawka330Band3Box0860 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0860_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_16_valid : leaf_relativeHlawka330Band3Box0860_16.Valid model_relativeHlawka330Band3Box0860 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0860_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_17_valid : leaf_relativeHlawka330Band3Box0860_17.Valid model_relativeHlawka330Band3Box0860 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0860_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_18_valid : leaf_relativeHlawka330Band3Box0860_18.Valid model_relativeHlawka330Band3Box0860 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0860_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_19_valid : leaf_relativeHlawka330Band3Box0860_19.Valid model_relativeHlawka330Band3Box0860 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0860_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0860_20_valid : leaf_relativeHlawka330Band3Box0860_20.Valid model_relativeHlawka330Band3Box0860 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0860) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0860_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0860 : tree_relativeHlawka330Band3Box0860.Valid model_relativeHlawka330Band3Box0860 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0860_0_valid,⟨leaf_relativeHlawka330Band3Box0860_1_valid,⟨leaf_relativeHlawka330Band3Box0860_2_valid,⟨leaf_relativeHlawka330Band3Box0860_3_valid,leaf_relativeHlawka330Band3Box0860_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0860_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0860_6_valid,leaf_relativeHlawka330Band3Box0860_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0860_8_valid,leaf_relativeHlawka330Band3Box0860_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0860_10_valid,leaf_relativeHlawka330Band3Box0860_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0860_12_valid,leaf_relativeHlawka330Band3Box0860_13_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0860_14_valid,leaf_relativeHlawka330Band3Box0860_15_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0860_16_valid,leaf_relativeHlawka330Band3Box0860_17_valid⟩,leaf_relativeHlawka330Band3Box0860_18_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0860_19_valid,leaf_relativeHlawka330Band3Box0860_20_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0860 (p : ℝ) (hpa : (1117/320 : ℝ)≤p) (hpb : p≤(447/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0860.orders model_relativeHlawka330Band3Box0860.signs := by
    simpa only [model_relativeHlawka330Band3Box0860,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0860.orders model_relativeHlawka330Band3Box0860.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0860.orders model_relativeHlawka330Band3Box0860.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0860.caps j).Valid (1117/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0860_0_valid
    · exact cap_relativeHlawka330Band3Box0860_1_valid
    · exact cap_relativeHlawka330Band3Box0860_2_valid
    · exact cap_relativeHlawka330Band3Box0860_3_valid
    · exact cap_relativeHlawka330Band3Box0860_4_valid
    · exact cap_relativeHlawka330Band3Box0860_5_valid
    · exact cap_relativeHlawka330Band3Box0860_6_valid
    · exact cap_relativeHlawka330Band3Box0860_7_valid
    · exact cap_relativeHlawka330Band3Box0860_8_valid
    · exact cap_relativeHlawka330Band3Box0860_9_valid
    · exact cap_relativeHlawka330Band3Box0860_10_valid
    · exact cap_relativeHlawka330Band3Box0860_11_valid
  have hExtra : model_relativeHlawka330Band3Box0860.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0860.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0860,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0860.signs i (model_relativeHlawka330Band3Box0860.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0860 p (1117/320 : ℝ) (447/128:ℚ) (447/319:ℚ) supportGridRelative447d128n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative447d128n64,support_relativeHlawka330Band3Box0860,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0860 valid_relativeHlawka330Band3Box0860
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1117/320 : ℝ)≤p) (hb : p≤(447/128 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9780684923/7707300000 : ℝ) (13480141587/6422750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0860 p ha hb X h he ht

#print axioms solution
