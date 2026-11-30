-- Prove2me | solution 1 for Hlawka330.b3r40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:42:44.596379+00:00
-- url     : https://prove2.me/submissions/45425de4-e326-4f0c-9dd7-a47a9124807e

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
private def cap_relativeHlawka330Band3Box0400_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002701/10000000000000:ℚ),(84327/50000000:ℚ),(84327/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_0_valid : cap_relativeHlawka330Band3Box0400_0.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_0) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980886770101/10000000000000:ℚ),(84283/50000000:ℚ),(1697713/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_1_valid : cap_relativeHlawka330Band3Box0400_1.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_1) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(84327/50000000:ℚ),(933183/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_2_valid : cap_relativeHlawka330Band3Box0400_2.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_2) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9980886770101/10000000000000:ℚ),(1697713/100000000:ℚ),(84283/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_3_valid : cap_relativeHlawka330Band3Box0400_3.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_3) (p:=(1111/320:ℚ)) (caps:=![⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(933183/100000000:ℚ),(84327/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_4_valid : cap_relativeHlawka330Band3Box0400_4.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_4) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(499044338577/500000000000:ℚ),(1697713/100000000:ℚ),(932699/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_5_valid : cap_relativeHlawka330Band3Box0400_5.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_5) (p:=(1111/320:ℚ)) (caps:=![⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010277/10000000000000:ℚ),(933183/100000000:ℚ),(933183/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_6_valid : cap_relativeHlawka330Band3Box0400_6.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_6) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0400_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499044338577/500000000000:ℚ),(932699/100000000:ℚ),(1697713/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0400_7_valid : cap_relativeHlawka330Band3Box0400_7.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0400_7) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20307804613/2500000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(20307804613/2500000000000:ℚ),(20307804613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0400 : ChartReplay 128 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 557267856706223284970982407924290138040442445048571276886019962042718235836292253678002940601264250369063268192297766770014835120724324398315480289386097711672705814874995555328852562832211623626374194622370692948676187228110691249487138175426277179425156502119568050151903871443844294504508226368920252843724921092725485402861355180373286944727046496860891503631500690396344123180830145698550195149631473129458186654654789923613611331248599151665909982729070710010542347276746062367064017807552411239899726708517373411260937080861086352996575293476655732425442670927346832717069358650920535458249020207578440362261775990460488294058582752461110007147130168559068205745181059893985613215352346672561226339865081681744650053529325449713250571875652141650934392857891009666606413362248383515805459107964754406556344213922344294039691390485380940295718436715137101777105016228968412189656710276023035746069302477768701988622261459554527785980453249068236415038820946204704769917109562348602068742989919963729300151279951026498802251130370468222821011430622408145851163933708529788392720851474177841696443945932509532268736158436394311201601240410626816055089810342289403512717502273653905657757114247837149387024969820287732344784324539670731457958045735114291334486047071260496119448025529696728588256988588985069832079459711365019880955068690759278475696815949487847964063992978623184962048196383144 j.val
  caps := ![cap_relativeHlawka330Band3Box0400_0,cap_relativeHlawka330Band3Box0400_1,cap_relativeHlawka330Band3Box0400_2,cap_relativeHlawka330Band3Box0400_3,cap_relativeHlawka330Band3Box0400_4,cap_relativeHlawka330Band3Box0400_5,cap_relativeHlawka330Band3Box0400_6,cap_relativeHlawka330Band3Box0400_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0400_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3971112033043309629795255560384692178303675292299566680518886807392782191333797536908144718880320216562252891328054864376218994920317424380073410070291665657405550915625213191738618412159816633932821417335469893863000798500210094798309422440939776 (-7304638912953209481389017/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3966080026370309594930668595779855660111911656633935255525566168535282399808925996047329430354374275088806608175119521325608467885971791276584912521779966220544153007563415873172815431559463449628943941641645281729733628859008223299542989352239360 (-1167261246855313503639/255530000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3968377600140269266222163275730821073005911530338749691464575180421454877785618156783036064029584783174820177075211996505307613804845016865496924553921276604645745802521256989463870350291163951650939565764862223823137464508553625522447881436270722 (-72996090192306012552267/15970625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3970731617610527500509725277435575233630257159439492712411367575786975080199531023940563107035975772646812557679146064727924976768002596915189052944209381381053022870072648915870484523005112651926089724432830045513645939746920127464656778352566400 (-3651969529169114228331287/798531250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3967527714816323119863656589804041104819245279063863672835270365148011805064147675566487402236673309916031376933010372400606956936895763863237387308307576333071986586690437550535133304857996516020331804370624522387137110854839394805414803561545987 (-7298045676181599434012683/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3971102369631767830273778854356557135812713805266511089032878187003869928134379872614677586002316596550441872079265171474428429857390182400694412784417999377270079867866459992251611643854735475120805480790907907758473231324002703287130051140157700 (-456538829376609211628547/99816406250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3970385037141606273365345093178571915489674056912795453747570614718643307813470967385178982855953023502218462935100624711496042675306188695319037126874372361137525552408843783663209403614895248160907336642474934360211226975144182180503673192874244 (-114114088063428581778663/24954101562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3971017404541611283710128095698189139189452647405787368004008488291059829810309187531600158008857224241070468211430877083039301022599543173279888689313721265505906558599327187565071256399578307547366389964063992170607516440882456900225747901821058 (-7304464789892571165029733/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3964900074331935023268392863786376742248014934446965866708415274434868545123775457087439147069981279736112325011722562068484398883909876779475635413862155428659516995307548920495272431657092731989127968831121459120200701195030650130818816278569090 (-583456986947600187597/127765000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3967409123137756347831366223160920329026843839699535253995560762351598043603915209151744655056567694553119982374724448263514117697388288549652085353556614752016357988478340747653825578230461972016552123176025882379287773714813283742753447285280898 (-7297827553118796648573021/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0400_10 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3968337513912878724220738194282068723157526123353704540270766826657065367436651406783624337385115395904672107411878718691543384652356609868467978559062043011074517253967402055312878085980406836465930755440619675044115571866647766027315232774381698 (-7299535251917521706188201/1597062500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0400 : ChartTree 54 8 :=
  .split 0 true
    (.split 2 false
      (.split 1 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0400_0)
              (.leaf leaf_relativeHlawka330Band3Box0400_1))
            (.leaf leaf_relativeHlawka330Band3Box0400_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0400_3)
            (.leaf leaf_relativeHlawka330Band3Box0400_4)))
        (.leaf leaf_relativeHlawka330Band3Box0400_5))
      (.leaf leaf_relativeHlawka330Band3Box0400_6))
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0400_7)
          (.leaf leaf_relativeHlawka330Band3Box0400_8))
        (.leaf leaf_relativeHlawka330Band3Box0400_9))
      (.leaf leaf_relativeHlawka330Band3Box0400_10))

private theorem support_relativeHlawka330Band3Box0400 : ∀ j, ((model_relativeHlawka330Band3Box0400.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0400_0_valid : leaf_relativeHlawka330Band3Box0400_0.Valid model_relativeHlawka330Band3Box0400 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0400_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_1_valid : leaf_relativeHlawka330Band3Box0400_1.Valid model_relativeHlawka330Band3Box0400 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0400_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_2_valid : leaf_relativeHlawka330Band3Box0400_2.Valid model_relativeHlawka330Band3Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0400_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_3_valid : leaf_relativeHlawka330Band3Box0400_3.Valid model_relativeHlawka330Band3Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0400_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_4_valid : leaf_relativeHlawka330Band3Box0400_4.Valid model_relativeHlawka330Band3Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0400_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_5_valid : leaf_relativeHlawka330Band3Box0400_5.Valid model_relativeHlawka330Band3Box0400 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0400_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_6_valid : leaf_relativeHlawka330Band3Box0400_6.Valid model_relativeHlawka330Band3Box0400 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0400_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_7_valid : leaf_relativeHlawka330Band3Box0400_7.Valid model_relativeHlawka330Band3Box0400 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0400_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_8_valid : leaf_relativeHlawka330Band3Box0400_8.Valid model_relativeHlawka330Band3Box0400 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0400_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_9_valid : leaf_relativeHlawka330Band3Box0400_9.Valid model_relativeHlawka330Band3Box0400 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0400_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0400_10_valid : leaf_relativeHlawka330Band3Box0400_10.Valid model_relativeHlawka330Band3Box0400 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0400) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0400_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0400 : tree_relativeHlawka330Band3Box0400.Valid model_relativeHlawka330Band3Box0400 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0400_0_valid,leaf_relativeHlawka330Band3Box0400_1_valid⟩,leaf_relativeHlawka330Band3Box0400_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0400_3_valid,leaf_relativeHlawka330Band3Box0400_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0400_5_valid⟩,leaf_relativeHlawka330Band3Box0400_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0400_7_valid,leaf_relativeHlawka330Band3Box0400_8_valid⟩,leaf_relativeHlawka330Band3Box0400_9_valid⟩,leaf_relativeHlawka330Band3Box0400_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0400 (p : ℝ) (hpa : (1111/320 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9677148209/7665900000 : ℝ) (13461104121/6388250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0400.orders model_relativeHlawka330Band3Box0400.signs := by
    simpa only [model_relativeHlawka330Band3Box0400,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0400.orders model_relativeHlawka330Band3Box0400.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0400.orders model_relativeHlawka330Band3Box0400.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0400.caps j).Valid (1111/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0400_0_valid
    · exact cap_relativeHlawka330Band3Box0400_1_valid
    · exact cap_relativeHlawka330Band3Box0400_2_valid
    · exact cap_relativeHlawka330Band3Box0400_3_valid
    · exact cap_relativeHlawka330Band3Box0400_4_valid
    · exact cap_relativeHlawka330Band3Box0400_5_valid
    · exact cap_relativeHlawka330Band3Box0400_6_valid
    · exact cap_relativeHlawka330Band3Box0400_7_valid
  have hExtra : model_relativeHlawka330Band3Box0400.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0400.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0400,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0400.signs i (model_relativeHlawka330Band3Box0400.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0400 p (1111/320 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0400,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0400 valid_relativeHlawka330Band3Box0400
private def cap_relativeHlawka330Band3Box0401_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002701/10000000000000:ℚ),(3801/12500000:ℚ),(84327/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0401_0_valid : cap_relativeHlawka330Band3Box0401_0.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0401_0) (p:=(1111/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(329925543/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(329925543/5000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0401_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499567982589/2500000000000:ℚ),(3069/1000000:ℚ),(84323/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0401_2_valid : cap_relativeHlawka330Band3Box0401_2.Valid (1111/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0401_2) (p:=(1111/320:ℚ)) (caps:=![⟨(329925543/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(329925543/5000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7321236757/10000000000000:ℚ),(7321236757/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0401 : ChartReplay 128 106 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 41209460892153092680831620175556526417740886698847874996930362453278315181492486268283438164820005378973903330600229748135190519606761530709063695188766783203151696307706430656221401866607918584796426169815019679190979691102285898228515445824498639943623377654088612724438364210073487809675491056444918179539405214135052221087346831782926812570756211533068251404873211681203888768798534017273224317448568852269285239553309760200412554608522497560518864691964233675602308120503152676839647032316275364145061313695837391551887034203705063206652896299357277898975819321867923865367839065885668413276852144220067769236603459487914105826015972070224835804836385572458205231757513167587813718943931136910081711060952353272310253334329937332551619612224147990662923323843599026718617921183851949774629808720432295372570767929355647886461857362946347129537805530238211146667189274133095635328900548640277537210410628250249454488108121609286552374579587876965188408609164221162306130181056534363727352049207954382196953053249514556662740838735782032317775196038571505846448958087737738723889249093124412592092147594404826505407316602004358265995981135850478466850822760327415482808820216504077501823145703029428062420404243436459597808211896617968251208795834982645186430573696273483319176527470967941799483867039272311634541766589556693300291590076301020741016062201067959052946710965073226088952263779959797188966291249769863786311241613703260153517871597899199728247056774244332955643150602394210074048905919591874486397549932770563564209991498330048407844729987689421247112281051628926034089643878041368675332411075088932775554705185586837668706941559396091142117794943113216513419906355563913320680440826518902385673132710626461868042142449038967338475353899808670647500791249768828785871851843781350254990762990837546035872165512991582478729835432423386327859602860837644792669574894031499339536551862747177380564964223604069467221684478297732819193924377466849163667109092438319476520057146450913776263865852252213565113380992164878431769096365895201547082498770600488423310314850269343486357007651387214666837005731026005947832215018910854977389053853307601902810179486785936478105110478167721064830625351872541040866844928452155499174952421006507309421603723327417158256839793888879188801512504235254685443927097308426641999374622257426751469065017588142220864322010371407132888304064823566466829295938218478732944186798913183623669751324670517416363749731740636324669298203696534283929556348160996242475337199164007912208859770854764661105413768132138932772315602540026259765520862421096810563838126598729968686317245734072413853239210147872351828838724520072264428600740012952651158535030421152245719388466014855817929698578132021188499426213 j.val
  caps := ![cap_relativeHlawka330Band3Box0401_0,cap_relativeHlawka330Band3Box0400_0,cap_relativeHlawka330Band3Box0401_2,cap_relativeHlawka330Band3Box0400_1,cap_relativeHlawka330Band3Box0400_3,cap_relativeHlawka330Band3Box0400_4,cap_relativeHlawka330Band3Box0400_5,cap_relativeHlawka330Band3Box0400_6,cap_relativeHlawka330Band3Box0400_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0401_0 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970964633458638759421263756976748314847734951273573502128786920986745014396057644396216323867233599835238075589404936735354974727612965505465694379834812723519303586659336095578341770446117394413216492791239781802877634854875170947796297568915585 (-584349425783608612533/127765000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_1 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970618365552893782651344440643845524431134029073880291880092288008871138086968690278860591660866048191954299555923595521232311266655400784000091210131129546521749377123507717806599290917269089495393394005324126695934816309019112027420227852075266 (-7303730822556601947345267/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_2 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3971396439487030521878582272566912769418485937924277946365358807341277694111154550230205070804872087007639976353602166734217352213510417939394917405397373950094059089216506668093703787879903150698719147898585510309311820471090690336236560760471810 (-3652581005229529476489549/798531250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_3 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3967643545520162426307172262422641973289655905754450940119868816438238747097792192772364756815668764252536518554100951521608389296098350234369590147050587890146856331618457811453800696484933081453280132525066845299027714786193559122823518653808897 (-912282343977867753904073/199632812500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_4 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970595887051114237246350295791120592520488775257631405843815002319926042492663609713767677383757883519997374474058401143311080982106798297687385014925708859722710116969966977725378801978301482179374093788700117400381352180177455387653669997019393 (-7303689414897300891289017/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_5 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3967481168949949029423897355076777371271891213589567807257145850809473834601091373722277877694505099524099309178590418715823632275101787415217997624091908621094676984875328072961446249123206351426692624242146974790469764361558020580517281903706369 (-912245035802359994095927/199632812500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_6 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970771182899291211314569377565218780313812352309072636762302381764800932761681801456816477906774865880283610640036314652820366514448123689799433621089763589589994144160059533212381722462408505676786099709658194874743566968491315823023054198993024 (-7304011835082798865795267/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_7 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970278947990101532206420013232097485103439363424477812210674643557266497745700800629519030382929142989218478739548375850572798157779437838994193913557364808889315620934704650529558161966589407136068306674572112260767278223776611178948044964909184 (-7303106565504011036843933/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_8 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3968996865933791901295723467486728492439439895303250731169561069295956257483223479021361259995952756846282908162729068869763435306574555788403864761973314508277292662328930645750344169733340066148821723435332383628284529128976839939998102023864580 (-1168119700064201770851/255530000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_9 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970813743585163097556374278985779073013312547068759330820737218025096508454162324782710535523426876341387692536403296254301610885095060606465086149650539050916603627644577342015253088432489171820007764182017035524602571223153130771219583896944897 (-1826022577140611777369661/399265625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_10 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970839451906433928348458212495220043534356866460670592422772588874545250624029727852238966375917739453659782859332342458124325081588498033168183125462845427508118359377164941291611424250523863170521156249377772551830651159434791264547652864868612 (-3652068702169539890233477/798531250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_11 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970328906004485275830879987090190239432916814074422874354172630929513380186033347588949666861804980232496265146390996852444369362791681974121328163512270829685490384419168059026308137863842659561156563407693423320791816107303912112808312542101765 (-365159917661768552352009/79853125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_12 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3971411833223474940811271866468859575048230776073995738661009407888192522370012656660303283336898145451763127218127367791295329320911120989550733235288792465844547434338244786064117884989512327984892717650145314692230741088472565146585917445869698 (-7305190503956508822780161/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_13 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3970431088116282509450873100373201645527044594737137926220199640211957379657063842381775508903271908885919421046488641559694484111641225902688435196317322825655214095885812241381745772292843545126247043143555990280626951586299555476602134513766530 (-7303386396674141721323911/1597062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_14 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3969611104669557949364935711421078029199175127026598711261947890041426114308036370861515139594263305348176999478005508533748896470346382958148325210542579871821543984873395260363272321658980524591470873525674327956202736315650694126895148978667650 (-1168300478897914783749/255530000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0401_15 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3968218245014096264745513218383822458685088785015040713864689658261569780772169921364196413201350018751649020094491880264158753724116128518023794146281371519720777192020052242510612090663576823163055112296626341019299861146901554737237744484024450 (-7299315858636816714329659/1597062500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0401 : ChartTree 106 9 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0401_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0401_1)
                  (.leaf leaf_relativeHlawka330Band3Box0401_2)))
              (.leaf leaf_relativeHlawka330Band3Box0401_3))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0401_4)
              (.leaf leaf_relativeHlawka330Band3Box0401_5)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0401_6)
              (.leaf leaf_relativeHlawka330Band3Box0401_7))
            (.leaf leaf_relativeHlawka330Band3Box0401_8)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0401_9)
          (.leaf leaf_relativeHlawka330Band3Box0401_10)))
      (.leaf leaf_relativeHlawka330Band3Box0401_11))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0401_12)
          (.leaf leaf_relativeHlawka330Band3Box0401_13))
        (.leaf leaf_relativeHlawka330Band3Box0401_14))
      (.leaf leaf_relativeHlawka330Band3Box0401_15))

private def supportIndex_relativeHlawka330Band3Box0401 {n : ℕ} (start : ℕ) (h : start+n≤106)
    (j : Fin n) : Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0401_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0401.support (supportIndex_relativeHlawka330Band3Box0401 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0401_through106 : ∀ j : Fin 42, ((model_relativeHlawka330Band3Box0401.support (supportIndex_relativeHlawka330Band3Box0401 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0401 : ∀ j, ((model_relativeHlawka330Band3Box0401.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0401 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0401_through64 a
    rwa [hEq] at hValid
  by_cases ht106 : j.val<106
  · let a : Fin 42 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0401 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0401_through106 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0401_0_valid : leaf_relativeHlawka330Band3Box0401_0.Valid model_relativeHlawka330Band3Box0401 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0401_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_1_valid : leaf_relativeHlawka330Band3Box0401_1.Valid model_relativeHlawka330Band3Box0401 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0401_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_2_valid : leaf_relativeHlawka330Band3Box0401_2.Valid model_relativeHlawka330Band3Box0401 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0401_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_3_valid : leaf_relativeHlawka330Band3Box0401_3.Valid model_relativeHlawka330Band3Box0401 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0401_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_4_valid : leaf_relativeHlawka330Band3Box0401_4.Valid model_relativeHlawka330Band3Box0401 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0401_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_5_valid : leaf_relativeHlawka330Band3Box0401_5.Valid model_relativeHlawka330Band3Box0401 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0401_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_6_valid : leaf_relativeHlawka330Band3Box0401_6.Valid model_relativeHlawka330Band3Box0401 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0401_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_7_valid : leaf_relativeHlawka330Band3Box0401_7.Valid model_relativeHlawka330Band3Box0401 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0401_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_8_valid : leaf_relativeHlawka330Band3Box0401_8.Valid model_relativeHlawka330Band3Box0401 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0401_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_9_valid : leaf_relativeHlawka330Band3Box0401_9.Valid model_relativeHlawka330Band3Box0401 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0401_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_10_valid : leaf_relativeHlawka330Band3Box0401_10.Valid model_relativeHlawka330Band3Box0401 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0401_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_11_valid : leaf_relativeHlawka330Band3Box0401_11.Valid model_relativeHlawka330Band3Box0401 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0401_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_12_valid : leaf_relativeHlawka330Band3Box0401_12.Valid model_relativeHlawka330Band3Box0401 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0401_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_13_valid : leaf_relativeHlawka330Band3Box0401_13.Valid model_relativeHlawka330Band3Box0401 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0401_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_14_valid : leaf_relativeHlawka330Band3Box0401_14.Valid model_relativeHlawka330Band3Box0401 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0401_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0401_15_valid : leaf_relativeHlawka330Band3Box0401_15.Valid model_relativeHlawka330Band3Box0401 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0401) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0401_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0401 : tree_relativeHlawka330Band3Box0401.Valid model_relativeHlawka330Band3Box0401 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0401_0_valid,⟨leaf_relativeHlawka330Band3Box0401_1_valid,leaf_relativeHlawka330Band3Box0401_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0401_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0401_4_valid,leaf_relativeHlawka330Band3Box0401_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0401_6_valid,leaf_relativeHlawka330Band3Box0401_7_valid⟩,leaf_relativeHlawka330Band3Box0401_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0401_9_valid,leaf_relativeHlawka330Band3Box0401_10_valid⟩⟩,leaf_relativeHlawka330Band3Box0401_11_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0401_12_valid,leaf_relativeHlawka330Band3Box0401_13_valid⟩,leaf_relativeHlawka330Band3Box0401_14_valid⟩,leaf_relativeHlawka330Band3Box0401_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0401 (p : ℝ) (hpa : (1111/320 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (9677148209/7665900000 : ℝ) (13461104121/6388250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0401.orders model_relativeHlawka330Band3Box0401.signs := by
    simpa only [model_relativeHlawka330Band3Box0401,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0401.orders model_relativeHlawka330Band3Box0401.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0401.orders model_relativeHlawka330Band3Box0401.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0401.caps j).Valid (1111/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0401_0_valid
    · exact cap_relativeHlawka330Band3Box0400_0_valid
    · exact cap_relativeHlawka330Band3Box0401_2_valid
    · exact cap_relativeHlawka330Band3Box0400_1_valid
    · exact cap_relativeHlawka330Band3Box0400_3_valid
    · exact cap_relativeHlawka330Band3Box0400_4_valid
    · exact cap_relativeHlawka330Band3Box0400_5_valid
    · exact cap_relativeHlawka330Band3Box0400_6_valid
    · exact cap_relativeHlawka330Band3Box0400_7_valid
  have hExtra : model_relativeHlawka330Band3Box0401.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0401.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0401,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0401.signs i (model_relativeHlawka330Band3Box0401.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0401 p (1111/320 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0401,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0401 valid_relativeHlawka330Band3Box0401
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1111/320 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (9677148209/7665900000 : ℝ) (13461104121/6388250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0400 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0401 p ha hb X h he ht

#print axioms solution
