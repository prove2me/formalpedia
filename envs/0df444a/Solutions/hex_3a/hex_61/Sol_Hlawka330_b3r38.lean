-- Prove2me | solution 1 for Hlawka330.b3r38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:32:19.860674+00:00
-- url     : https://prove2.me/submissions/142584a4-d598-4938-8d19-57041d24cf74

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (111/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (552976285417/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1514236301377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3052976285417/2500000000000 : ℝ) ^ (111/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3052976285417/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(111/32:ℚ)) ⟨3052976285417, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2745228288609/2000000000000 : ℝ) ^ (111/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2745228288609/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(111/32:ℚ)) ⟨2745228288609, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (111/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(321996403/255300000:ℚ),(448597707/212750000:ℚ),(727283/1000000:ℚ),(552976285417/2500000000000:ℚ),(1514236301377/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0380_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(84953/50000000:ℚ),(938069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_0_valid : cap_relativeHlawka330Band3Box0380_0.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_0) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(84953/50000000:ℚ),(84953/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_1_valid : cap_relativeHlawka330Band3Box0380_1.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_1) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(938069/100000000:ℚ),(84953/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_2_valid : cap_relativeHlawka330Band3Box0380_2.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_2) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(311899873353/312500000000:ℚ),(1706231/100000000:ℚ),(169817/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_3_valid : cap_relativeHlawka330Band3Box0380_3.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_3) (p:=(111/32:ℚ)) (caps:=![⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980795942523/10000000000000:ℚ),(937579/100000000:ℚ),(1706231/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_4_valid : cap_relativeHlawka330Band3Box0380_4.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_4) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(938069/100000000:ℚ),(938069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_5_valid : cap_relativeHlawka330Band3Box0380_5.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_5) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961613051433/10000000000000:ℚ),(85267/5000000:ℚ),(85267/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_6_valid : cap_relativeHlawka330Band3Box0380_6.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_6) (p:=(111/32:ℚ)) (caps:=![⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0380_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9980795942523/10000000000000:ℚ),(1706231/100000000:ℚ),(937579/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0380_7_valid : cap_relativeHlawka330Band3Box0380_7.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0380_7) (p:=(111/32:ℚ)) (caps:=![⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0380 : ChartReplay 128 112 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 9481888247917096331289440797415091349415041589299942951908149649844074894253331112810801916705717419256821806261383375757110383864262127499280042452291446909153158153334220295878481504731079518127214218739839186571066255593439232176387694138929050314031798722945236334983255695545193137677864276984610358465507044344184216582506243724058372037652643477421674699740015124623597516556850576453700030045271154364690625711507479399096028373718990263459646265389762194982921039745060212326588047997114049739017396724546546349993347950936078656054874529312914333323260334344685404247576756511135080417806405843540292161256748761044153127272226661443834001815153734938824750536110121834554350696653651714011899580048799779300245563088049870495044390989171359020862654890366574609956173067705289743538676197482936719496686394713063818437030670862785980643072994347025304889543317428669679499732137162644003168638580087877227860800704339563400648537117619921799765794090972535747828932674714775634918410553308734463365135369897434866122052751235287198836131807625198330001267111437369878678517975344899703372600673643067253487288118995251910180465694722921345038566394870893789581068311218480884846051244461981181988035319868804409099675824296292547944211159509935633613580866961259356121220456413787655791659705532941386608786873530442082955532210438416466822308638744879706666163016573042321230284615686779923529765493485220452509851207784334877931027507881505544459679527733739031628647534129476173233942221694863585219253162698825894177126068008889355981164178258282448931923687811250816683615167939816900404769344138523478271213323621183726104584587290817533347720661352188085509284894752179522198912949695742271208689319726222290651523289107190154328848958906905811711357285213267365423868503739083239452661087307988170004746552135453474176654105973709514726433255368184460959792562883584122314909547147642327620596636310707279928860323737117340853415989330858205901221873114818361730418862383478235175619635255502943148892053229282082564955622549594273348627127636240184783285377639005698470792440315977974596370669271557586801200015676201669856457551730681571486897682041551575391730324775605381929529558682581972794574637928162433612586542427506561804385414523851734981472902595855040564631789598212159572730643067702731321729027809139245081139634148063747821637126909083297008478806436915219986260644799298258676115510634927732693845778978981546230585504687651004500059340644036965766357272768439622392771652721569158225617526328349137572217585798390570065417932640210465465956435617307581251057610981131270049960813634943687809192024120415866828051617034235006604466628059376922941017591802914045438353523129899963836252850252468045935824873308749549929860442672375844804023687888273572156637093433065127964802139471094489111719018876162515300477612913377457709539507859504352162864872547515521194 j.val
  caps := ![cap_relativeHlawka330Band3Box0380_0,cap_relativeHlawka330Band3Box0380_1,cap_relativeHlawka330Band3Box0380_2,cap_relativeHlawka330Band3Box0380_3,cap_relativeHlawka330Band3Box0380_4,cap_relativeHlawka330Band3Box0380_5,cap_relativeHlawka330Band3Box0380_6,cap_relativeHlawka330Band3Box0380_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0380_0 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3965620219890685339319307217879613917231980595679026387851112877024474199265387510936901444039824787704367739265300953427422796873859355969751133239128865749789573467335226865438217759683309692559413656993123357876809226974509173980654439590383745 (-971729507165179832937477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_1 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964300343736945703563726507745197686958154194140127663142375306063375040910879794173225572133348229001577447982531625849562788859652932204763031371552541729540089599330470749358182439180340959781250646492410567070218432654093025523215902682738817 (-1942812164015573323737477/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_2 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964290732419267322483712232102316554632515835467302746064317631366629915898100043714178715010746981741212328130829909100564995733016069353917384466676055043591018718093366863619659930456058103084939157909304957411296696620695209968506300989337729 (-38856149696819155023/8510000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_3 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3963942589134463589675621035690838532531396820693944773059240770425104086548816020041272689377160909125910208482758456654728407944741637967628928165687543978524245859579757442222067687837777345089661666546051223714420146584105465123756701966954625 (-971318416634018227737477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_4 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3950596558247054132285184604717295685540484264813422970349554067237509205908375714440710918411542229054961666363445286834619690750766138888824756114797326004540757315701730489948506915553587222751067496399571653292912560085807972680467740776222849 (-30977540306931188127/6808000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_5 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3965342403320603529080820306950664677734594945738969642507839609382753670035279610092345742250027473167326253057024054180681474571787498184504935586322472718880765520945948546683042902919979322732634262044361844570282832169217614862534416259535107 (-1943322857055134751800181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_6 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964395180614094576044207347472945678602555917092822380280540236987405337200483513806784200839432723278192987500083528128327887209019037653795513208863504251777192436369556012611235099343606437633631639316427886363646915499200057776226435259355395 (-9714293194085294649/2127500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_7 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964215040036681614214529369870340404591813142284677561504263961110814506640587242396995599364489311631607278808035549424980537336173276508810764515502751195527780988488305853561797160003744539344554002875908147755423200473362324585164392503103747 (-121423147114414580814831/26593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_8 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3965137856768488264981156995026197678472961856912432671808527599816404581675489290172764308958888530283651773054165607574534544894995618588041185631912130183154207188913963961830852672250898656937842488978604201647199626682386924938714967935930498 (-1943222614238163087/425500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_9 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964045630794996581889571175983257866716438100967671356973015650006861949868469373176751647443980880800288357160630749360537799662755664729439925385382324323167802613311166397580408019701447134863392647954056889615753559268223765834087773071655042 (-242835919878342120995781/53187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_10 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3964131116823780063386383081292311640382348598787248376265620054042471970400483799706096978591195417440289012002077482544340419755780025127913414592712364495401517770230915761139457336317599337372485613079717926497216263721504124257799880556859654 (-77709169528034160583659/17020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_11 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3961522907350200184065925277490650100059354591803417080962100289781412508797320608633618824956831088252230715488079426557545413639078979184428811323089071201687595574618317960711592369754916629501574222967456743219393772020242343610907215086145799 (-1941451097897844089737431/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_12 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3965486000053292441229350317602165384003358892135774090480713854132865517812765937359932019504382778734151235772766231736126583222243931746152534340135614221032079867215453554574210855415277269688104672822554947055722421485031577702782801361424647 (-1943393268651528203737431/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0380_13 : ReplayLeaf 112 8 := (decodeReplayLeaf 16 3959652399067121092328941981028253437137496773479984229847546588321376305356611034332062402925155123763113827018010845413949612695040353318609507612525465725671978069875773355389828429402418067006563414664181370018638514356095133889075923387076871 (-1940534324383981193599977/425500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0380 : ChartTree 112 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0380_0)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0380_1)
            (.leaf leaf_relativeHlawka330Band3Box0380_2)))
        (.leaf leaf_relativeHlawka330Band3Box0380_3))
      (.leaf leaf_relativeHlawka330Band3Box0380_4))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0380_5)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0380_6)
              (.leaf leaf_relativeHlawka330Band3Box0380_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0380_8)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0380_9)
              (.leaf leaf_relativeHlawka330Band3Box0380_10))))
        (.leaf leaf_relativeHlawka330Band3Box0380_11))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0380_12)
        (.leaf leaf_relativeHlawka330Band3Box0380_13)))

private def supportIndex_relativeHlawka330Band3Box0380 {n : ℕ} (start : ℕ) (h : start+n≤112)
    (j : Fin n) : Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0380_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0380.support (supportIndex_relativeHlawka330Band3Box0380 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0380_through112 : ∀ j : Fin 48, ((model_relativeHlawka330Band3Box0380.support (supportIndex_relativeHlawka330Band3Box0380 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0380 : ∀ j, ((model_relativeHlawka330Band3Box0380.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0380 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0380_through64 a
    rwa [hEq] at hValid
  by_cases ht112 : j.val<112
  · let a : Fin 48 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0380 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0380_through112 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0380_0_valid : leaf_relativeHlawka330Band3Box0380_0.Valid model_relativeHlawka330Band3Box0380 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0380_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_1_valid : leaf_relativeHlawka330Band3Box0380_1.Valid model_relativeHlawka330Band3Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0380_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_2_valid : leaf_relativeHlawka330Band3Box0380_2.Valid model_relativeHlawka330Band3Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0380_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_3_valid : leaf_relativeHlawka330Band3Box0380_3.Valid model_relativeHlawka330Band3Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0380_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_4_valid : leaf_relativeHlawka330Band3Box0380_4.Valid model_relativeHlawka330Band3Box0380 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0380_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_5_valid : leaf_relativeHlawka330Band3Box0380_5.Valid model_relativeHlawka330Band3Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0380_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_6_valid : leaf_relativeHlawka330Band3Box0380_6.Valid model_relativeHlawka330Band3Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0380_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_7_valid : leaf_relativeHlawka330Band3Box0380_7.Valid model_relativeHlawka330Band3Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0380_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_8_valid : leaf_relativeHlawka330Band3Box0380_8.Valid model_relativeHlawka330Band3Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0380_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_9_valid : leaf_relativeHlawka330Band3Box0380_9.Valid model_relativeHlawka330Band3Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0380_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_10_valid : leaf_relativeHlawka330Band3Box0380_10.Valid model_relativeHlawka330Band3Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0380_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_11_valid : leaf_relativeHlawka330Band3Box0380_11.Valid model_relativeHlawka330Band3Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0380_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_12_valid : leaf_relativeHlawka330Band3Box0380_12.Valid model_relativeHlawka330Band3Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0380_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0380_13_valid : leaf_relativeHlawka330Band3Box0380_13.Valid model_relativeHlawka330Band3Box0380 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0380) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0380_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0380 : tree_relativeHlawka330Band3Box0380.Valid model_relativeHlawka330Band3Box0380 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0380_0_valid,⟨leaf_relativeHlawka330Band3Box0380_1_valid,leaf_relativeHlawka330Band3Box0380_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0380_3_valid⟩,leaf_relativeHlawka330Band3Box0380_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0380_5_valid,⟨leaf_relativeHlawka330Band3Box0380_6_valid,leaf_relativeHlawka330Band3Box0380_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0380_8_valid,⟨leaf_relativeHlawka330Band3Box0380_9_valid,leaf_relativeHlawka330Band3Box0380_10_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0380_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0380_12_valid,leaf_relativeHlawka330Band3Box0380_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0380 (p : ℝ) (hpa : (111/32 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0380.orders model_relativeHlawka330Band3Box0380.signs := by
    simpa only [model_relativeHlawka330Band3Box0380,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0380.orders model_relativeHlawka330Band3Box0380.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0380.orders model_relativeHlawka330Band3Box0380.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0380.caps j).Valid (111/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0380_0_valid
    · exact cap_relativeHlawka330Band3Box0380_1_valid
    · exact cap_relativeHlawka330Band3Box0380_2_valid
    · exact cap_relativeHlawka330Band3Box0380_3_valid
    · exact cap_relativeHlawka330Band3Box0380_4_valid
    · exact cap_relativeHlawka330Band3Box0380_5_valid
    · exact cap_relativeHlawka330Band3Box0380_6_valid
    · exact cap_relativeHlawka330Band3Box0380_7_valid
  have hExtra : model_relativeHlawka330Band3Box0380.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0380.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0380,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0380.signs i (model_relativeHlawka330Band3Box0380.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0380 p (111/32 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0380,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0380 valid_relativeHlawka330Band3Box0380
private def cap_relativeHlawka330Band3Box0381_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311899873353/312500000000:ℚ),(169817/100000000:ℚ),(1706231/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0381_4_valid : cap_relativeHlawka330Band3Box0381_4.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0381_4) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0381 : ChartReplay 128 89 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 686745768386255416822865947199618732056610890224585916759406833599348502615089796915914441097062756202918399920601460610131251356430763098661841180986777721901449851118472075360913406479821214237861201327065322052536964960907355158766664048096199870555956258002298422634905790586223336372167982110653927393463761585241614862629121049573551137706300940894956827683840871870053038452297923633274420115393870730133138932922452353274988423039865019084699381451625930362067107026149568869391371129984059883608764187174168274663450765113465024804458900729566230855059423972378189723122287578578252281136975087345721324814107337238803997328769640839556919543669696587655393789967662828222714297555690453846531372762628390197168098225739987364616774390623854869875728333795984675062227788348892855776518052488590278652631588049853189855766772991378305696977102867762835270702529330980341539902451795182049192062734030647919219096817935714404143627750763357594598071447623164600464659055738983085375977556887903425248357761914643257629861523945942929674054854335012892000816912143246319230616495487715045686135354623761368803124699433147499967384696557404866290317945882137943967427364336625807852997054595814570715619407006585866350853414551331309671758285069368730191546717868655285467693345519291569724184170047340861452712965668410935882393500111903210732790015976911263446064687619314585661221775627578982409062828711426808348081265532344152034053613859782117659556997585315895568709946485594581642116902483755839980848270988580858268044619511101735523091966986782326931479452750482508785782873701144078465169264686507659107438127494474621420734070975147573219119652386761055367364491347142338411662868101921054601000396920200544506958900607762562139486204852788924295074871697492351682843975227791856020608847688110942324947426180132694208864951642373543255697365730999048044842530203815147194981615138402930228010746331128417247321208028925460030686175946964600554749064130158957075663958348583642012837778511957225922796223554694390699435772961332750330938597478149966482981155424256500031337587600029774062383003791505219131549465803899350001347565828599421316165921051950614953469287805842452696868787124993793614642376719812354334678790850599110438665144217390148597828351762273689403144283339825408588 j.val
  caps := ![cap_relativeHlawka330Band3Box0380_5,cap_relativeHlawka330Band3Box0380_0,cap_relativeHlawka330Band3Box0380_1,cap_relativeHlawka330Band3Box0380_3,cap_relativeHlawka330Band3Box0381_4,cap_relativeHlawka330Band3Box0380_6,cap_relativeHlawka330Band3Box0380_7,cap_relativeHlawka330Band3Box0380_2,cap_relativeHlawka330Band3Box0380_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0381_0 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3965269185396498715303254753411321964602871885099537546706325826318695120461771189989151475711907219755750592815758046342600955031877325923073932044421275711259270104128151570264606988285949150270754107899740473418483102233062473966508333398151424 (-77731478892129844579299/17020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_1 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3964823287978230680269434228390374912783796174032713198294198950877531089310925098658658502847000921680420589936308925465126920217029924803553320417121509108340132265387807881343103148314345733508166758088072882214433467812576105318952979785240834 (-9715342288806512787/2127500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_2 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3959902449608354027337219829380135265857435229831625803239286888226608177547354774107947783520204467166720132483102066617794145460097198065047131216686549502570540563742682410361243485508533077042321617139995769260465933284988478189560367830544514 (-121291055321218738772669/26593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_3 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3965480478103840386800482008400416007958763021381779074665453001651630655143392032562360292739011955754288827400482369206593844311727010932119663042744402982175208213340219663082379708873754170465360667234164716680070048853422960663462930404790530 (-388678106983025086652577/85100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_4 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3961429138397238101150455508878558524781450807505753821010080223785145381642634314318598982920714273193946667805056538833953491561391809086698141326651620165825404713236090669133172967524313199981761150505609855919633968014945859436214143149289602 (-60668908040491144975397/13296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_5 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3964377338466100404101516029477273991625922519025701944827232000798040600727383763522246575288491235516839853732263954591665427514558659883456432756190152786856809314119447362813257858299748282577423860620034438410481550046735270368706724318859521 (-971424954819073175312477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_6 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3964928413393274360197694515675643176466044231665593655480359020439061088059331450665200436945849976077494795294894197503368273338829077378663770070363832194031602340231527692392718447325578405008259581478156323439603028761331920393153301109723393 (-242889997553069460506693/53187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_7 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3964784972942173414228804340593436051146008300707690855384920789474877039744839415699346174214544649383336587353074520504691379940609160633296117969413988407395974960622773929978294223915833442291052936681940403807066582297647324783186876571418752 (-38860993821875776593/8510000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_8 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3963723143737599610063763813286877500816178018979713554312146787630671617198815287003977964316794776049228778251399202943892960179037804891544926045706717906945224006199179130416514237872517853623409474515099003679048981194547134586605500791025792 (-242816158407926403431693/53187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_9 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3963906956932337474583997047912172154676193223110897742382775018698435611195204180063370235607392575014460903225399780495645094515282280630566606938087347356582780726467911963211243034156112901170202588663563054264048805012671868999499969041453313 (-121413711890097854485169/26593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_10 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3964660051859281944851734545670673582866105343944335527939705190446205529529184374705964945172342388490691774692652398549750640506726785233455685631356549722517299921879112278469077606437034041396453364284018043444628160795915133010038775779873025 (-1942988446170357714766067/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_11 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3965209407688985340326762203299506191528180066016565510526742414076871951210643889109052365306752777260933842379240764698795068446940442864659402271534976873240344457979895019104249024139413359471402104946268066934405372587870467069885744201519361 (-194325768342412477757859/42550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0381_12 : ReplayLeaf 89 9 := (decodeReplayLeaf 16 3965401816371077530476406225705561156972682880127753034050107760599133181168981689335835099130481545562533284152947631906835395999852597189878469031525470514249030106486487147135218425345296007972393016447382407190180264598173423107753229431144576 (-1943351984334433490049977/425500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0381 : ChartTree 89 9 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0381_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0381_1)
              (.leaf leaf_relativeHlawka330Band3Box0381_2))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0381_3)
              (.leaf leaf_relativeHlawka330Band3Box0381_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0381_5)
            (.leaf leaf_relativeHlawka330Band3Box0381_6)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0381_7)
          (.leaf leaf_relativeHlawka330Band3Box0381_8)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0381_9)
            (.leaf leaf_relativeHlawka330Band3Box0381_10))
          (.leaf leaf_relativeHlawka330Band3Box0381_11))
        (.leaf leaf_relativeHlawka330Band3Box0381_12)))

private def supportIndex_relativeHlawka330Band3Box0381 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0381_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0381.support (supportIndex_relativeHlawka330Band3Box0381 0 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0381_through89 : ∀ j : Fin 25, ((model_relativeHlawka330Band3Box0381.support (supportIndex_relativeHlawka330Band3Box0381 64 (by decide) j)).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0381 : ∀ j, ((model_relativeHlawka330Band3Box0381.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0381 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0381_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0381 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0381_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0381_0_valid : leaf_relativeHlawka330Band3Box0381_0.Valid model_relativeHlawka330Band3Box0381 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0381_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_1_valid : leaf_relativeHlawka330Band3Box0381_1.Valid model_relativeHlawka330Band3Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0381_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_2_valid : leaf_relativeHlawka330Band3Box0381_2.Valid model_relativeHlawka330Band3Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0381_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_3_valid : leaf_relativeHlawka330Band3Box0381_3.Valid model_relativeHlawka330Band3Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0381_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_4_valid : leaf_relativeHlawka330Band3Box0381_4.Valid model_relativeHlawka330Band3Box0381 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0381_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_5_valid : leaf_relativeHlawka330Band3Box0381_5.Valid model_relativeHlawka330Band3Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0381_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_6_valid : leaf_relativeHlawka330Band3Box0381_6.Valid model_relativeHlawka330Band3Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0381_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_7_valid : leaf_relativeHlawka330Band3Box0381_7.Valid model_relativeHlawka330Band3Box0381 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0381_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_8_valid : leaf_relativeHlawka330Band3Box0381_8.Valid model_relativeHlawka330Band3Box0381 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0381_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_9_valid : leaf_relativeHlawka330Band3Box0381_9.Valid model_relativeHlawka330Band3Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0381_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_10_valid : leaf_relativeHlawka330Band3Box0381_10.Valid model_relativeHlawka330Band3Box0381 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0381_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_11_valid : leaf_relativeHlawka330Band3Box0381_11.Valid model_relativeHlawka330Band3Box0381 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0381_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0381_12_valid : leaf_relativeHlawka330Band3Box0381_12.Valid model_relativeHlawka330Band3Box0381 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0381) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0381_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0381 : tree_relativeHlawka330Band3Box0381.Valid model_relativeHlawka330Band3Box0381 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0381_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0381_1_valid,leaf_relativeHlawka330Band3Box0381_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0381_3_valid,leaf_relativeHlawka330Band3Box0381_4_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0381_5_valid,leaf_relativeHlawka330Band3Box0381_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0381_7_valid,leaf_relativeHlawka330Band3Box0381_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0381_9_valid,leaf_relativeHlawka330Band3Box0381_10_valid⟩,leaf_relativeHlawka330Band3Box0381_11_valid⟩,leaf_relativeHlawka330Band3Box0381_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0381 (p : ℝ) (hpa : (111/32 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0381.orders model_relativeHlawka330Band3Box0381.signs := by
    simpa only [model_relativeHlawka330Band3Box0381,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0381.orders model_relativeHlawka330Band3Box0381.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0381.orders model_relativeHlawka330Band3Box0381.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0381.caps j).Valid (111/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0380_5_valid
    · exact cap_relativeHlawka330Band3Box0380_0_valid
    · exact cap_relativeHlawka330Band3Box0380_1_valid
    · exact cap_relativeHlawka330Band3Box0380_3_valid
    · exact cap_relativeHlawka330Band3Box0381_4_valid
    · exact cap_relativeHlawka330Band3Box0380_6_valid
    · exact cap_relativeHlawka330Band3Box0380_7_valid
    · exact cap_relativeHlawka330Band3Box0380_2_valid
    · exact cap_relativeHlawka330Band3Box0380_4_valid
  have hExtra : model_relativeHlawka330Band3Box0381.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0381.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0381,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0381.signs i (model_relativeHlawka330Band3Box0381.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0381 p (111/32 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0381,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0381 valid_relativeHlawka330Band3Box0381
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (111/32 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0380 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0381 p ha hb X h he ht

#print axioms solution
