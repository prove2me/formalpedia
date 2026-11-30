-- Prove2me | solution 1 for Hlawka330.b3r32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:19:16.90004+00:00
-- url     : https://prove2.me/submissions/e6a28e93-9aa6-4bf6-8f0f-7e43200dede3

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

def gridExponentsRelative139d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109863511595, 10109863511598), (10220071668478, 10220071668481), (10330622888198, 10330622888201),
  (10441515607618, 10441515607621), (10552748282526, 10552748282529), (10664319387272, 10664319387275), (10776227414403, 10776227414406),
  (10888470874314, 10888470874317), (11001048294908, 11001048294911), (11113958221262, 11113958221265), (11227199215305, 11227199215308),
  (11340769855502, 11340769855505), (11454668736545, 11454668736548), (11568894469059, 11568894469062), (11683445679304, 11683445679307),
  (11798321008895, 11798321008898), (11913519114524, 11913519114527), (12029038667690, 12029038667693), (12144878354431, 12144878354434),
  (12261036875076, 12261036875079), (12377512943984, 12377512943987), (12494305289305, 12494305289308), (12611412652740, 12611412652743),
  (12728833789309, 12728833789312), (12846567467118, 12846567467121), (12964612467143, 12964612467146), (13082967583010, 13082967583013),
  (13201631620781, 13201631620784), (13320603398752, 13320603398755), (13439881747243, 13439881747246), (13559465508409, 13559465508412),
  (13679353536037, 13679353536040), (13799544695366, 13799544695369), (13920037862895, 13920037862898), (14040831926207, 14040831926210),
  (14161925783791, 14161925783794), (14283318344867, 14283318344870), (14405008529221, 14405008529224), (14526995267034, 14526995267037),
  (14649277498726, 14649277498729), (14771854174795, 14771854174798), (14894724255660, 14894724255663), (15017886711515, 15017886711518),
  (15141340522173, 15141340522176), (15265084676927, 15265084676930), (15389118174404, 15389118174407), (15513440022426, 15513440022429),
  (15638049237876, 15638049237879), (15762944846560, 15762944846563), (15888125883080, 15888125883083), (16013591390702, 16013591390705),
  (16139340421235, 16139340421238), (16265372034901, 16265372034904), (16391685300220, 16391685300223), (16518279293889, 16518279293892),
  (16645153100666, 16645153100669), (16772305813257, 16772305813260), (16899736532204, 16899736532207), (17027444365772, 17027444365775),
  (17155428429850, 17155428429853), (17283687847837, 17283687847840), (17412221750543, 17412221750546), (17541029276087, 17541029276090),
  (17670109569798, 17670109569801), (17799461784116, 17799461784119), (17929085078498, 17929085078501), (18058978619322, 18058978619325),
  (18189141579796, 18189141579799), (18319573139869, 18319573139872), (18450272486139, 18450272486142), (18581238811767, 18581238811770),
  (18712471316391, 18712471316394), (18843969206045, 18843969206048), (18975731693069, 18975731693072), (19107757996038, 19107757996041),
  (19240047339671, 19240047339674), (19372598954762, 19372598954765), (19505412078100, 19505412078103), (19638485952389, 19638485952392),
  (19771819826181, 19771819826184), (19905412953797, 19905412953800), (20039264595261, 20039264595264), (20173374016222, 20173374016225),
  (20307740487892, 20307740487895), (20442363286973, 20442363286976), (20577241695592, 20577241695595), (20712375001236, 20712375001239),
  (20847762496685, 20847762496688), (20983403479949, 20983403479952), (21119297254207, 21119297254210), (21255443127744, 21255443127747),
  (21391840413889, 21391840413892), (21528488430958, 21528488430961), (21665386502196, 21665386502199), (21802533955714, 21802533955717),
  (21939930124439, 21939930124442), (22077574346055, 22077574346058), (22215465962947, 22215465962950), (22353604322147, 22353604322150),
  (22491988775286, 22491988775289), (22630618678533, 22630618678536), (22769493392551, 22769493392554), (22908612282441, 22908612282444),
  (23047974717697, 23047974717700), (23187580072153, 23187580072156), (23327427723934, 23327427723937), (23467517055413, 23467517055416),
  (23607847453160, 23607847453163), (23748418307895, 23748418307898), (23889229014447, 23889229014450), (24030278971707, 24030278971710),
  (24171567582581, 24171567582584), (24313094253950, 24313094253953), (24454858396627, 24454858396630), (24596859425312, 24596859425315),
  (24739096758555, 24739096758558), (24881569818709, 24881569818712), (25024278031897, 25024278031900), (25167220827964, 25167220827967),
  (25310397640446, 25310397640449), (25453807906523, 25453807906526), (25597451066990, 25597451066993), (25741326566212, 25741326566215),
  (25885433852089, 25885433852092), (26029772376024, 26029772376027), (26174341592879, 26174341592882), (26319140960948, 26319140960951),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative139d40n128[i.val]!⟩

theorem supportGridValidRelative139d40n128 : supportGridRelative139d40n128.Valid (139/99:ℚ) (139/99:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0320_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_0_valid : cap_relativeHlawka330Band3Box0320_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_1_valid : cap_relativeHlawka330Band3Box0320_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_2_valid : cap_relativeHlawka330Band3Box0320_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_2) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_3_valid : cap_relativeHlawka330Band3Box0320_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_4_valid : cap_relativeHlawka330Band3Box0320_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_5_valid : cap_relativeHlawka330Band3Box0320_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_5) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_6_valid : cap_relativeHlawka330Band3Box0320_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_6) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_7_valid : cap_relativeHlawka330Band3Box0320_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_7) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0320_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0320_8_valid : cap_relativeHlawka330Band3Box0320_8.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0320_8) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0320 : ChartReplay 128 83 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 1648077206979332096710038244929333553209703030445340953824089889668566034588657425945904959580547409807916082544657152523841825697318750353453738532041194166683819092891514910583665467285673964176317154699117036781430550046764080445196339585309561569649323068129106770021261677654955851841877483277002412987827927100321155275620679810372802607433662612424797518249022124776185571123341407240724485731374465603130935028938793751530870635409481971951463906829994282120518130443046725113098446347275699343881849686711430105403666311815807410065755250111060053021598098512639496823858519989491269046752096169794346062594999044011563357100435947958916692918036834213089143272266198078898635090166318984021961072296686458584441036860220280188210215728801564236934114083578352874868830240120393864839898789801016937318924605960155599130323168436746500918912915954063090696256753371829244039872834304677455915057262586173439556917267905608271781516034597487266682235069695604302132778078770334390174195647998629087359802202862347834984249619975619891052604688329031204030045667529381293016847951959703116108320786768518305067772760978323079953407540760590099813308307093843037299583818505382016761600894770207147170305996706207270510761687430569722417016028189900923497148835408363324053897064659153456836611808704629950918423388258884937641573041269593478408136157201712974806607491783848243815149938677130295444101541985708364859460216191892394017203761482540605923450065246258468523099453859042385311952060061325062979591250010811872213465747985973937485998576149219172513792257000848522147145009974991952194128583703109467420864418603375715277048565233863623149522700173390551891675302287226730730281646253875985630780893625821986894934168465720680202473406646848139871396122593926804770193746983010603991876585767176459779911305506341648073065233504855272060589320601328717623302687111753726039773523767401725728340809100643885830047825842205240455896404227749987071861582735247272143375473103194193630932126002752523057451241721081171593866474938960366595044758828440686313172609113429793527833069647352547745678573953596153246893945004755225472775368 j.val
  caps := ![cap_relativeHlawka330Band3Box0320_0,cap_relativeHlawka330Band3Box0320_1,cap_relativeHlawka330Band3Box0320_2,cap_relativeHlawka330Band3Box0320_3,cap_relativeHlawka330Band3Box0320_4,cap_relativeHlawka330Band3Box0320_5,cap_relativeHlawka330Band3Box0320_6,cap_relativeHlawka330Band3Box0320_7,cap_relativeHlawka330Band3Box0320_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0320_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952713496547905000444776190995888320748669941708229942497804560716497534484593896197501885798910674702916152627958213511163527585711949838910209049400700989984325446880298428718268974709586378391596612748748160420714237041793016199843565716213889 (-3625581397032381982138413/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952663069688756482086502785827352876495095170238563843036390463895354559181099883544679384473161669028180478290797101970199560922928570588065949976806200105785051501654962756953465745716247161582674601620830379424792875692551419515129565774098561 (-3625535220298497169411707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952597353280888948457838149979676891106952765440574759484919321796748456979645009655941960616278214842123228629650082407026621731167259205586344992157917750897889526480986514931675622377460640104462887138964354486171028031630244671786026380329089 (-906368728154797018764309/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952658824038942394638824274410436112837773946064652178086679644260861601855257518827677802849897387591333439807371331904007076204118531826459116379740957137993706882113603704779827053031503613434199041660683405080062546344568557640387705743548545 (-290042504055311262699/63710000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952505251331534840802896821954232551211454031544729240760886243933792428843264694665094402644187031432810418318819492031428121673618648310918741865377109172564512325551050948570060160505835642612815160426523545040206656740864362569356351351447681 (-3625390422273318468822501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952414269400229602391159571596327607099527318589545831449825570992729922799820899029254365598659090199909469153292562141167972572639644211069007184677638938903623867012458412833269782583351674466242629895750145590642863186795446901746875461910659 (-3625306948676829961186707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952517467342351171853554301265142001214285413366824965118485175174393689476369452394359724569362687443134053550488014274624471882358663671566117103202257372480018000665895988804996532283537397155667714580661806543033481583169624453056619145752707 (-3625401559951458058872501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3953116260247809853325243984469211968111171391544507371858902414647429597443722480439078460626840920687458060381871623463488519502984423508459660163509353602812954179797372948285814493821809975897301910588323939166096794778454854771115713907769606 (-3625950823105301929327821/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3953161269345231846964175557084099110020247298622776736805470474562500889088272927301635819895536493432836867635046623865623288546553234769994277404485613338121979502716073515607313963084643025601112167061083197662961254419709859899411785287581958 (-725198423046222106857723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3953092140789353245377434391592124530639014471247293512446258582507526607451331082975422421202354855588006215384658080817783649401927784256143597025050936883558649922855319346282262819932261492030382134006506262121062619495894400207404968133144707 (-3625928754827136741410001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952465920465153387130607029841729442107588285958915269943335089222983676030382462372164813864669357435015132194469786303328370749956358778218931323878678897952403015787582136870311231631708965364161815963283261881875242532059913182943191962861830 (-3625354294753989267241971/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3952479959761166517086993457949648732535040840848283275637143427844754071262920861857921931606833604553123532871222972213776742648020777973937627490558340345209104524901535097312313067036619183842558546095759823929059827519788722621839792279240966 (-3625367194650504442499409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0320_12 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3951943679491015414141481437873026907007665473268776700031381894271460116882998822954822438644961004373689739984611693780186974443422127812072020396456433398764545508183986849224277126746689926819845983536065897518632161733401161645947396869964040 (-3624875295401138152551279/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0320 : ChartTree 83 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0320_0)
            (.leaf leaf_relativeHlawka330Band3Box0320_1))
          (.leaf leaf_relativeHlawka330Band3Box0320_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0320_3)
          (.leaf leaf_relativeHlawka330Band3Box0320_4)))
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0320_5)
            (.leaf leaf_relativeHlawka330Band3Box0320_6))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0320_7)
            (.leaf leaf_relativeHlawka330Band3Box0320_8)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0320_9)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0320_10)
            (.leaf leaf_relativeHlawka330Band3Box0320_11)))))
    (.leaf leaf_relativeHlawka330Band3Box0320_12)

private def supportIndex_relativeHlawka330Band3Box0320 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0320_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0320.support (supportIndex_relativeHlawka330Band3Box0320 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0320_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band3Box0320.support (supportIndex_relativeHlawka330Band3Box0320 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0320 : ∀ j, ((model_relativeHlawka330Band3Box0320.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0320 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0320_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0320 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0320_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0320_0_valid : leaf_relativeHlawka330Band3Box0320_0.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0320_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_1_valid : leaf_relativeHlawka330Band3Box0320_1.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0320_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_2_valid : leaf_relativeHlawka330Band3Box0320_2.Valid model_relativeHlawka330Band3Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0320_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_3_valid : leaf_relativeHlawka330Band3Box0320_3.Valid model_relativeHlawka330Band3Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0320_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_4_valid : leaf_relativeHlawka330Band3Box0320_4.Valid model_relativeHlawka330Band3Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0320_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_5_valid : leaf_relativeHlawka330Band3Box0320_5.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0320_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_6_valid : leaf_relativeHlawka330Band3Box0320_6.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0320_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_7_valid : leaf_relativeHlawka330Band3Box0320_7.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0320_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_8_valid : leaf_relativeHlawka330Band3Box0320_8.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0320_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_9_valid : leaf_relativeHlawka330Band3Box0320_9.Valid model_relativeHlawka330Band3Box0320 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0320_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_10_valid : leaf_relativeHlawka330Band3Box0320_10.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0320_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_11_valid : leaf_relativeHlawka330Band3Box0320_11.Valid model_relativeHlawka330Band3Box0320 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0320_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0320_12_valid : leaf_relativeHlawka330Band3Box0320_12.Valid model_relativeHlawka330Band3Box0320 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0320) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0320_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0320 : tree_relativeHlawka330Band3Box0320.Valid model_relativeHlawka330Band3Box0320 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0320_0_valid,leaf_relativeHlawka330Band3Box0320_1_valid⟩,leaf_relativeHlawka330Band3Box0320_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0320_3_valid,leaf_relativeHlawka330Band3Box0320_4_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0320_5_valid,leaf_relativeHlawka330Band3Box0320_6_valid⟩,⟨leaf_relativeHlawka330Band3Box0320_7_valid,leaf_relativeHlawka330Band3Box0320_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0320_9_valid,⟨leaf_relativeHlawka330Band3Box0320_10_valid,leaf_relativeHlawka330Band3Box0320_11_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0320_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0320 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0320.orders model_relativeHlawka330Band3Box0320.signs := by
    simpa only [model_relativeHlawka330Band3Box0320,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0320.orders model_relativeHlawka330Band3Box0320.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0320.orders model_relativeHlawka330Band3Box0320.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0320.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0320_0_valid
    · exact cap_relativeHlawka330Band3Box0320_1_valid
    · exact cap_relativeHlawka330Band3Box0320_2_valid
    · exact cap_relativeHlawka330Band3Box0320_3_valid
    · exact cap_relativeHlawka330Band3Box0320_4_valid
    · exact cap_relativeHlawka330Band3Box0320_5_valid
    · exact cap_relativeHlawka330Band3Box0320_6_valid
    · exact cap_relativeHlawka330Band3Box0320_7_valid
    · exact cap_relativeHlawka330Band3Box0320_8_valid
  have hExtra : model_relativeHlawka330Band3Box0320.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0320.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0320,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0320.signs i (model_relativeHlawka330Band3Box0320.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0320 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0320,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0320 valid_relativeHlawka330Band3Box0320
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0320 p ha hb X h he ht

#print axioms solution
