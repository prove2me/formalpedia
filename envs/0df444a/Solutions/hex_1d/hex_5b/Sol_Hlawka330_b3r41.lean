-- Prove2me | solution 1 for Hlawka330.b3r41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:47:36.259131+00:00
-- url     : https://prove2.me/submissions/5f21e1cb-0bb1-48e7-8d5c-8224d9581041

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1111/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (552427221661/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (756260074997/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3052427221661/2500000000000 : ℝ) ^ (1111/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3052427221661/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(1111/320:ℚ)) ⟨3052427221661, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6861114518319/5000000000000 : ℝ) ^ (1111/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6861114518319/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1111/320:ℚ)) ⟨6861114518319, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1111/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(9677148209/7665900000:ℚ),(13461104121/6388250000:ℚ),(727283/1000000:ℚ),(552427221661/2500000000000:ℚ),(756260074997/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0410_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002701/10000000000000:ℚ),(84327/50000000:ℚ),(84327/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_0_valid : cap_relativeHlawka330Band3Box0410_0.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_0) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980886770101/10000000000000:ℚ),(84283/50000000:ℚ),(1697713/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_1_valid : cap_relativeHlawka330Band3Box0410_1.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_1) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9980886770101/10000000000000:ℚ),(1697713/100000000:ℚ),(84283/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_2_valid : cap_relativeHlawka330Band3Box0410_2.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_2) (p:=(1111/320:ℚ)) (caps:=![⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(84327/50000000:ℚ),(933183/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_3_valid : cap_relativeHlawka330Band3Box0410_3.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_3) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(933183/100000000:ℚ),(84327/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_4_valid : cap_relativeHlawka330Band3Box0410_4.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_4) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(499044338577/500000000000:ℚ),(1697713/100000000:ℚ),(932699/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_5_valid : cap_relativeHlawka330Band3Box0410_5.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_5) (p:=(1111/320:ℚ)) (caps:=![⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(933183/100000000:ℚ),(933183/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_6_valid : cap_relativeHlawka330Band3Box0410_6.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_6) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0410_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499044338577/500000000000:ℚ),(932699/100000000:ℚ),(1697713/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0410_7_valid : cap_relativeHlawka330Band3Box0410_7.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0410_7) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0410 : ChartReplay 128 63 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 52945144060729687551351996405923977490820104821421032215154627383424316720666127799844928614690209546829557230441466364091052936378045985354880780419253792096536547739722319266122909030380729487800636516447998693089957928060421126525019693293449884506060152218295824150348827945640615510953160252379600615994573314547673884687768370746299635872291302384169843523529642578660311407701362087546284723203842619807895277147272386469883458580676113522433579568078424887301085905587186211456036123400537915883932152912829838329385518124276125566949901491827031038658960607251167881959011800514404066253941837883351727677027053168985627163241295114626354727589494266757092012378586684936365340490791727631223053318420844811643026747074158954353895445175985663591309139766772545015017666509851304290091920694409567348494788444535665089432010677934173782214159072487416889709224197813206721674037901596734215389804916502513452136143081663268685198921113106583213567331411571688507361985083171887347341783419094292790004325594445330529512593781208499192114081988914323112808416456134931878585239076568239589649557261691665816794422174232064477011739811276569559333612407776859914135354372591400055423013037435330421389903324501603914104119097335369293152463499281360991387236263414358257393173315495771518673662659978939481030149167621412345502167699890804326069105585590042231935882028112289408204562774402462407948821002649517012619340764855758352041140699891442713665515149996326185810676041339388378536033646247182049093590052374148116636932725556848009531446990840788498061917462377383305500567686633867207609566017426629989726906960240 j.val
  caps := ![cap_relativeHlawka330Band3Box0410_0,cap_relativeHlawka330Band3Box0410_1,cap_relativeHlawka330Band3Box0410_2,cap_relativeHlawka330Band3Box0410_3,cap_relativeHlawka330Band3Box0410_4,cap_relativeHlawka330Band3Box0410_5,cap_relativeHlawka330Band3Box0410_6,cap_relativeHlawka330Band3Box0410_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0410_0 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971439703440049911004293500048404678145763564939438328243492474192418222642134858893721696031415710828343467777426033054713232191489230425615710974443521469448922614369279797336371746869626771896849983128932299279508471005125660310124466476187904 (-7305241774394834663601699/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_1 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3967090152416095995972115313238367859007923420725731508451596398949955923665847375895451854918877032341327475304796106288863468113980084088287395372769127984003724810065156586342807988864935138116327359317991971418794276619375150472935196806643968 (-233511709467646549911/51106000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_2 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971382452284879908523887684787630418478767824583736443699914033994584838943004449100753270693014176081817377106135793480472361947218177105511692903960359790584078190885022966961502820518453019771695844057078966827868566830622980692379998729306368 (-456571018561992682315239/99816406250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_3 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971175587555872751239189455997645704932352431408000887601086507829307073366895209632749316730555279028724846403044618089049161043638347850576418302854098587520852503258044850738172377096822890371874198302340799777400160942584384504740034798891138 (-3652377846362226883832137/798531250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_4 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971063012718454777086380564847862319119630001007917530378240353579398858297978850912403481589000984809138253588595003592158388444328586812506909193759692200181197011278579344443909121310772646269596426437089668823865801826549329712394526781899011 (-456534290445100619582223/99816406250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_5 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971012012826816598926199187206227761349904398512165567006688906716758845321998337380046056407052938345724501090940844416212741664072646807988060095643680397069766530361900097467847401153500419193755863598712972797383609476806029102520237827838080 (-7304454930560027473973483/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_6 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3967700067361253740168248916409680207550256805097674891162967106999328127561040695772196518441283934500991013185434918122823911760648514258597898818311319673513000369784743277237298836216301624794426150432757934812462845000538173130692790668824704 (-7298362685958412150431433/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_7 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3970860940624820987760637042708013786560489545589694978337314759092225457755893245719512977398712155516205321068947534511846865979954267384584720789836474553377200823961439697773235604152833525700893657131507162368665802704839520362517586590986368 (-7304177036959740628653387/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_8 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3970873599433471246796268614686513959026487093189509470908490818351009579682433435849968089823463322154244130934529631839197506981729480567609257969975694870383819739294409773286571600251666826767557381528217470133249880019557450832685208226205824 (-730420026398919585166607/159706250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0410_9 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3971099035624551226714884725718131744132572665939040828065544150620172069077190929871311922878050955862374525503778308526478974233777905443585150072228630066571340985379196780666163171452865134491283467844547666091884765190822918996548907335975174 (-7304614871776250997032841/1597062500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0410 : ChartTree 63 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0410_0)
              (.leaf leaf_relativeHlawka330Band3Box0410_1))
            (.leaf leaf_relativeHlawka330Band3Box0410_2))
          (.leaf leaf_relativeHlawka330Band3Box0410_3))
        (.leaf leaf_relativeHlawka330Band3Box0410_4))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0410_5)
            (.leaf leaf_relativeHlawka330Band3Box0410_6))
          (.leaf leaf_relativeHlawka330Band3Box0410_7))
        (.leaf leaf_relativeHlawka330Band3Box0410_8)))
    (.leaf leaf_relativeHlawka330Band3Box0410_9)

private theorem support_relativeHlawka330Band3Box0410 : ∀ j, ((model_relativeHlawka330Band3Box0410.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0410_0_valid : leaf_relativeHlawka330Band3Box0410_0.Valid model_relativeHlawka330Band3Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0410_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_1_valid : leaf_relativeHlawka330Band3Box0410_1.Valid model_relativeHlawka330Band3Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0410_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_2_valid : leaf_relativeHlawka330Band3Box0410_2.Valid model_relativeHlawka330Band3Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0410_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_3_valid : leaf_relativeHlawka330Band3Box0410_3.Valid model_relativeHlawka330Band3Box0410 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0410_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_4_valid : leaf_relativeHlawka330Band3Box0410_4.Valid model_relativeHlawka330Band3Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0410_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_5_valid : leaf_relativeHlawka330Band3Box0410_5.Valid model_relativeHlawka330Band3Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0410_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_6_valid : leaf_relativeHlawka330Band3Box0410_6.Valid model_relativeHlawka330Band3Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0410_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_7_valid : leaf_relativeHlawka330Band3Box0410_7.Valid model_relativeHlawka330Band3Box0410 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0410_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_8_valid : leaf_relativeHlawka330Band3Box0410_8.Valid model_relativeHlawka330Band3Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0410_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0410_9_valid : leaf_relativeHlawka330Band3Box0410_9.Valid model_relativeHlawka330Band3Box0410 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0410) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0410_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0410 : tree_relativeHlawka330Band3Box0410.Valid model_relativeHlawka330Band3Box0410 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0410_0_valid,leaf_relativeHlawka330Band3Box0410_1_valid⟩,leaf_relativeHlawka330Band3Box0410_2_valid⟩,leaf_relativeHlawka330Band3Box0410_3_valid⟩,leaf_relativeHlawka330Band3Box0410_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0410_5_valid,leaf_relativeHlawka330Band3Box0410_6_valid⟩,leaf_relativeHlawka330Band3Box0410_7_valid⟩,leaf_relativeHlawka330Band3Box0410_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0410_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0410 (p : ℝ) (hpa : (1111/320 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9677148209/7665900000 : ℝ) (13461104121/6388250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0410.orders model_relativeHlawka330Band3Box0410.signs := by
    simpa only [model_relativeHlawka330Band3Box0410,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0410.orders model_relativeHlawka330Band3Box0410.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0410.orders model_relativeHlawka330Band3Box0410.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0410.caps j).Valid (1111/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0410_0_valid
    · exact cap_relativeHlawka330Band3Box0410_1_valid
    · exact cap_relativeHlawka330Band3Box0410_2_valid
    · exact cap_relativeHlawka330Band3Box0410_3_valid
    · exact cap_relativeHlawka330Band3Box0410_4_valid
    · exact cap_relativeHlawka330Band3Box0410_5_valid
    · exact cap_relativeHlawka330Band3Box0410_6_valid
    · exact cap_relativeHlawka330Band3Box0410_7_valid
  have hExtra : model_relativeHlawka330Band3Box0410.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0410.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0410,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0410.signs i (model_relativeHlawka330Band3Box0410.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0410 p (1111/320 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0410,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0410 valid_relativeHlawka330Band3Box0410
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1111/320 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9677148209/7665900000 : ℝ) (13461104121/6388250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0410 p ha hb X h he ht

#print axioms solution
