-- Prove2me | solution 1 for Hlawka330.b0r81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:53:44.160708+00:00
-- url     : https://prove2.me/submissions/ec2e9f07-5402-4dfe-ad22-cb05d9aa7197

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

def gridExponentsRelative1069d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111688646580, 10111688646583), (10223747811983, 10223747811986), (10336175861032, 10336175861035),
  (10448971178214, 10448971178217), (10562132167295, 10562132167298), (10675657250950, 10675657250953), (10789544870397, 10789544870400),
  (10903793485042, 10903793485045), (11018401572138, 11018401572141), (11133367626443, 11133367626446), (11248690159902, 11248690159905),
  (11364367701319, 11364367701322), (11480398796055, 11480398796058), (11596782005718, 11596782005721), (11713515907874, 11713515907877),
  (11830599095757, 11830599095760), (11948030177989, 11948030177992), (12065807778306, 12065807778309), (12183930535290, 12183930535293),
  (12302397102115, 12302397102118), (12421206146283, 12421206146286), (12540356349386, 12540356349389), (12659846406858, 12659846406861),
  (12779675027739, 12779675027742), (12899840934449, 12899840934452), (13020342862556, 13020342862559), (13141179560563, 13141179560566),
  (13262349789687, 13262349789690), (13383852323653, 13383852323656), (13505685948487, 13505685948490), (13627849462315, 13627849462318),
  (13750341675168, 13750341675171), (13873161408792, 13873161408795), (13996307496455, 13996307496458), (14119778782770, 14119778782773),
  (14243574123513, 14243574123516), (14367692385445, 14367692385448), (14492132446146, 14492132446149), (14616893193843, 14616893193846),
  (14741973527248, 14741973527251), (14867372355394, 14867372355397), (14993088597483, 14993088597486), (15119121182726, 15119121182729),
  (15245469050197, 15245469050200), (15372131148682, 15372131148685), (15499106436536, 15499106436539), (15626393881541, 15626393881544),
  (15753992460769, 15753992460772), (15881901160441, 15881901160444), (16010118975800, 16010118975803), (16138644910977, 16138644910980),
  (16267477978862, 16267477978865), (16396617200983, 16396617200986), (16526061607378, 16526061607381), (16655810236478, 16655810236481),
  (16785862134988, 16785862134991), (16916216357770, 16916216357773), (17046871967733, 17046871967736), (17177828035716, 17177828035719),
  (17309083640384, 17309083640387), (17440637868116, 17440637868119), (17572489812905, 17572489812908), (17704638576252, 17704638576255),
  (17837083267062, 17837083267065), (17969823001552, 17969823001555), (18102856903146, 18102856903149), (18236184102382, 18236184102385),
  (18369803736822, 18369803736825), (18503714950951, 18503714950954), (18637916896096, 18637916896099), (18772408730331, 18772408730334),
  (18907189618390, 18907189618393), (19042258731585, 19042258731588), (19177615247716, 19177615247719), (19313258350995, 19313258350998),
  (19449187231958, 19449187231961), (19585401087391, 19585401087394), (19721899120247, 19721899120250), (19858680539572, 19858680539575),
  (19995744560425, 19995744560428), (20133090403810, 20133090403813), (20270717296598, 20270717296601), (20408624471454, 20408624471457),
  (20546811166772, 20546811166775), (20685276626599, 20685276626602), (20824020100571, 20824020100574), (20963040843844, 20963040843847),
  (21102338117028, 21102338117031), (21241911186123, 21241911186126), (21381759322453, 21381759322456), (21521881802604, 21521881802607),
  (21662277908363, 21662277908366), (21802946926657, 21802946926660), (21943888149492, 21943888149495), (22085100873894, 22085100873897),
  (22226584401854, 22226584401857), (22368338040267, 22368338040270), (22510361100876, 22510361100879), (22652652900221, 22652652900224),
  (22795212759581, 22795212759584), (22938040004920, 22938040004923), (23081133966838, 23081133966841), (23224493980515, 23224493980518),
  (23368119385661, 23368119385664), (23512009526468, 23512009526471), (23656163751559, 23656163751562), (23800581413938, 23800581413941),
  (23945261870943, 23945261870946), (24090204484199, 24090204484202), (24235408619572, 24235408619575), (24380873647122, 24380873647125),
  (24526598941057, 24526598941060), (24672583879691, 24672583879694), (24818827845399, 24818827845402), (24965330224571, 24965330224574),
  (25112090407576, 25112090407579), (25259107788712, 25259107788715), (25406381766170, 25406381766173), (25553911741995, 25553911741998),
  (25701697122038, 25701697122041), (25849737315924, 25849737315927), (25998031737010, 25998031737013), (26146579802346, 26146579802349),
  (26295380932639, 26295380932642), (26444434552213, 26444434552216), (26593740088976, 26593740088979), (26743296974379, 26743296974382),
  (26893104643383, 26893104643386)
]

def supportGridRelative1069d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1069d320n128[i.val]!⟩

theorem supportGridValidRelative1069d320n128 : supportGridRelative1069d320n128.Valid (1069/749:ℚ) (1069/749:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (267/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (461649685477/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1589923483957/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2461649685477/2000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2461649685477/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(267/80:ℚ)) ⟨2461649685477, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6949085955671/5000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6949085955671/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(267/80:ℚ)) ⟨6949085955671, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (267/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118694827/97900000:ℚ),(430460037/195800000:ℚ),(22401/31250:ℚ),(461649685477/2000000000000:ℚ),(1589923483957/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0810_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(45913/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_0_valid : cap_relativeHlawka330Band0Box0810_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(957744261/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(957744261/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_1_valid : cap_relativeHlawka330Band0Box0810_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(199953482099/200000000000:ℚ),(231969/100000000:ℚ),(52257/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_2_valid : cap_relativeHlawka330Band0Box0810_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_2) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(957744261/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(957744261/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(45913/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_3_valid : cap_relativeHlawka330Band0Box0810_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_3) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(199953482099/200000000000:ℚ),(52257/12500000:ℚ),(231969/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_4_valid : cap_relativeHlawka330Band0Box0810_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_4) (p:=(267/80:ℚ)) (caps:=![⟨(957744261/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(957744261/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_5_valid : cap_relativeHlawka330Band0Box0810_5.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_5) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_6_valid : cap_relativeHlawka330Band0Box0810_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_6) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_7_valid : cap_relativeHlawka330Band0Box0810_7.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_7) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_8_valid : cap_relativeHlawka330Band0Box0810_8.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_8) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1052917/50000000:ℚ),(1168121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_9_valid : cap_relativeHlawka330Band0Box0810_9.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_9) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_10_valid : cap_relativeHlawka330Band0Box0810_10.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_10) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0810_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0810_11_valid : cap_relativeHlawka330Band0Box0810_11.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0810_11) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0810 : ChartReplay 128 71 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1069d320n128 (by decide) (1069/749:ℚ) 33589730771291614564644052520346204436860778617714352056069186166033915610746138591860428485044862122940468170332742336235891050958144945791738624122590377102209024587639146131609617296589216829941920322288231227005080514750464955291655394388155279603475453333972923499104712438621974931823754472002320635959567312462579296615286503187059952360168970676218343706427601297366412209668309967922218944429759758406159392865130050509698089464058019066916254070699512054353382353514728940073501257967196815065821911932413028864046142178604472385028428357376766470048679216580844251758613612267338766222937528711813703595839967192666250606961922024763321783249045609822238627709984194231035982229506405700997349610715953613183455380714740727573041832644702048329293539039608642572731396599032772246782085897733620095162364923080338405510300820031211475835345101421222126935694474239839510546780150006401172835538891157320755499857815086246966289319216907211747763954409732705446677794322275913505252805530747046055673168335724385395497605788525427194622121348093529830124771478417359483508511597304735463466498977818983837352738640618812699328571022311248539610692018578227894439930983651146620723403057141744691014980233012883816159427813670001728631122293993350666350806334253795433295610088849509519416283496681803234337334691696643690100551546940692546783957369368599590649325578144582734235662987363348756168868047767668223907817028630974896323856451443633954895208888436017740529096288372872498323263183343272522426833108655599687388687822477215312254622939409256741714525269085848533868623454838546066319593941244467676512626606816452699992048483087329426119295408722386385183307102729724102815092526073649190622630161741504231142027198019033800526450480612505402271195502386643397446233344430437958046799223099088339651541134469588968701 j.val
  caps := ![cap_relativeHlawka330Band0Box0810_0,cap_relativeHlawka330Band0Box0810_1,cap_relativeHlawka330Band0Box0810_2,cap_relativeHlawka330Band0Box0810_3,cap_relativeHlawka330Band0Box0810_4,cap_relativeHlawka330Band0Box0810_5,cap_relativeHlawka330Band0Box0810_6,cap_relativeHlawka330Band0Box0810_7,cap_relativeHlawka330Band0Box0810_8,cap_relativeHlawka330Band0Box0810_9,cap_relativeHlawka330Band0Box0810_10,cap_relativeHlawka330Band0Box0810_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0810_0 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3711101327579720600425800288827497578021768438185124205318518666548062948568980232456993348728795605349343503059720141007772282234323328424782013697581713318344130105273234669545129757049868033395973424691430136555754817960465618040319411162525827 (-523070487018066125470293/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_1 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3711036600955244938980897140502868724177629350002388857502850148182332563967031220690503882453820156584630748531530516208796630590635805432777160017724436233283062850540284316892980833189678965618346125186246757325947215640841924229610141337739522 (-261530685954342977060259/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_2 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3711173034781804948749699087066287366572614911276447458636596049958235836251535206447363078737869823823571637593171373206412644365540522772179142479332646949253803103930102429013573938904285451657184432667337727939261692565995203257176203103265026 (-523080600577172326195743/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_3 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3706166710383143537493750495002799840358277573896030819715676813822438125179150493764253171009353200214137181726210632351455268748927647051396120013948664094185043170695687425203711886787523309080699696480298805317136045961586742786260673498407169 (-1044749939404020866387601/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_4 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3710927724782082545121596370971846331290721024710725998018684885659055994108652309881124216644869697029714233622450302167748475199469125157726348463691057142704440239585001489756984873603671609053969774367072408471915755758934506502319638934937857 (-1046092044057687174681429/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_5 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3709798512166033216860432545165903990625633229881230418710398440396510199837177070908289324618834109625983485173251576599542269646275583694448194735319892914625954616285270035594301865997954169120956646145038007332337886603122366928899964415873154 (-261443431646070685914471/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_6 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3710600314854656183534628446477281994781780227475951157155180985608819563971480892200212204825032704951275035282796659294021459062465404758628161400906815808072485039942935884927981273161242005673534524605158673729969330873472076637415718947873031 (-1045999747347101838035799/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_7 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3707654224587234994349221724342010224584989135161517327678553740892205304321658253496908186115918519617316115952522723510927026626023835415305456677255634282172223281590149640538446172911288662837658220093479979507346605376370512733824075512897799 (-1045169311122761853677241/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_8 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3710234824313553579578863645470461529217879070623221923568036472482704658814900564203806797916810347649012681105472719674951245974537389372468074740856005484824877283805176388502374021481613568961313292642344752313263228130779195708550877147164800 (-1045896713971014755309943/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_9 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3707614424876088635903663943917804357527058973689845940960939867015141504163311002245536336441360024958641853692739406778410202384999043766487445158019264486179474990029674563832269264967248076174811639270053296894691665275290525820621320318980224 (-261289510510465985135343/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_10 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3709403562545541927058783603756638125677183832899029502934851259861052675626569996528517366500312839270177215682869310004799414275113066591576790839424344791753533572426195787710720457470088656572404984602700414211360379512467112752901041492754560 (-261415602559365647260557/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_11 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3710953328915627700574722537525296030004106273132940017627328403982230514509768459773740960353868249588815206720750846883354594770433310377982378370012358220774170269537223933210117522069574233409618756450807401303129174059309837740773081337610368 (-261524822350960835238789/61187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0810_12 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3709097406914120133639385367540396606491186738847292231369355653789686445706355760106052966930029725032102077624564375087206704752823966266443293462678390633906086224025827697665304934798950688794400182331179317660050325922914887295973233893855360 (-1045576093172807000285799/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0810 : ChartTree 71 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box0810_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0810_1)
                  (.leaf leaf_relativeHlawka330Band0Box0810_2)))
              (.leaf leaf_relativeHlawka330Band0Box0810_3))
            (.leaf leaf_relativeHlawka330Band0Box0810_4))
          (.leaf leaf_relativeHlawka330Band0Box0810_5))
        (.leaf leaf_relativeHlawka330Band0Box0810_6))
      (.leaf leaf_relativeHlawka330Band0Box0810_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0810_8)
            (.leaf leaf_relativeHlawka330Band0Box0810_9))
          (.leaf leaf_relativeHlawka330Band0Box0810_10))
        (.leaf leaf_relativeHlawka330Band0Box0810_11))
      (.leaf leaf_relativeHlawka330Band0Box0810_12))

private def supportIndex_relativeHlawka330Band0Box0810 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0810_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0810.support (supportIndex_relativeHlawka330Band0Box0810 0 (by decide) j)).witness).Valid supportGridRelative1069d320n128 (1069/749:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0810_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band0Box0810.support (supportIndex_relativeHlawka330Band0Box0810 64 (by decide) j)).witness).Valid supportGridRelative1069d320n128 (1069/749:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0810 : ∀ j, ((model_relativeHlawka330Band0Box0810.support j).witness).Valid supportGridRelative1069d320n128 (1069/749:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0810 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0810_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0810 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0810_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0810_0_valid : leaf_relativeHlawka330Band0Box0810_0.Valid model_relativeHlawka330Band0Box0810 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0810_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_1_valid : leaf_relativeHlawka330Band0Box0810_1.Valid model_relativeHlawka330Band0Box0810 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0810_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_2_valid : leaf_relativeHlawka330Band0Box0810_2.Valid model_relativeHlawka330Band0Box0810 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0810_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_3_valid : leaf_relativeHlawka330Band0Box0810_3.Valid model_relativeHlawka330Band0Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0810_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_4_valid : leaf_relativeHlawka330Band0Box0810_4.Valid model_relativeHlawka330Band0Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0810_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_5_valid : leaf_relativeHlawka330Band0Box0810_5.Valid model_relativeHlawka330Band0Box0810 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0810_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_6_valid : leaf_relativeHlawka330Band0Box0810_6.Valid model_relativeHlawka330Band0Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0810_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_7_valid : leaf_relativeHlawka330Band0Box0810_7.Valid model_relativeHlawka330Band0Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0810_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_8_valid : leaf_relativeHlawka330Band0Box0810_8.Valid model_relativeHlawka330Band0Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0810_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_9_valid : leaf_relativeHlawka330Band0Box0810_9.Valid model_relativeHlawka330Band0Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0810_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_10_valid : leaf_relativeHlawka330Band0Box0810_10.Valid model_relativeHlawka330Band0Box0810 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0810_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_11_valid : leaf_relativeHlawka330Band0Box0810_11.Valid model_relativeHlawka330Band0Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0810_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0810_12_valid : leaf_relativeHlawka330Band0Box0810_12.Valid model_relativeHlawka330Band0Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0810_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0810 : tree_relativeHlawka330Band0Box0810.Valid model_relativeHlawka330Band0Box0810 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0810_0_valid,⟨leaf_relativeHlawka330Band0Box0810_1_valid,leaf_relativeHlawka330Band0Box0810_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0810_3_valid⟩,leaf_relativeHlawka330Band0Box0810_4_valid⟩,leaf_relativeHlawka330Band0Box0810_5_valid⟩,leaf_relativeHlawka330Band0Box0810_6_valid⟩,leaf_relativeHlawka330Band0Box0810_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0810_8_valid,leaf_relativeHlawka330Band0Box0810_9_valid⟩,leaf_relativeHlawka330Band0Box0810_10_valid⟩,leaf_relativeHlawka330Band0Box0810_11_valid⟩,leaf_relativeHlawka330Band0Box0810_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0810 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(1069/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0810.orders model_relativeHlawka330Band0Box0810.signs := by
    simpa only [model_relativeHlawka330Band0Box0810,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0810.orders model_relativeHlawka330Band0Box0810.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0810.orders model_relativeHlawka330Band0Box0810.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0810.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0810_0_valid
    · exact cap_relativeHlawka330Band0Box0810_1_valid
    · exact cap_relativeHlawka330Band0Box0810_2_valid
    · exact cap_relativeHlawka330Band0Box0810_3_valid
    · exact cap_relativeHlawka330Band0Box0810_4_valid
    · exact cap_relativeHlawka330Band0Box0810_5_valid
    · exact cap_relativeHlawka330Band0Box0810_6_valid
    · exact cap_relativeHlawka330Band0Box0810_7_valid
    · exact cap_relativeHlawka330Band0Box0810_8_valid
    · exact cap_relativeHlawka330Band0Box0810_9_valid
    · exact cap_relativeHlawka330Band0Box0810_10_valid
    · exact cap_relativeHlawka330Band0Box0810_11_valid
  have hExtra : model_relativeHlawka330Band0Box0810.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0810.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0810,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0810.signs i (model_relativeHlawka330Band0Box0810.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0810 p (267/80 : ℝ) (1069/320:ℚ) (1069/749:ℚ) supportGridRelative1069d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1069d320n128,support_relativeHlawka330Band0Box0810,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0810 valid_relativeHlawka330Band0Box0810
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(1069/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0810 p ha hb X h he ht

#print axioms solution
