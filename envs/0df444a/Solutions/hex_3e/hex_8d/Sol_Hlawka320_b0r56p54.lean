-- Prove2me | solution 1 for Hlawka320.b0r56p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:18:48.938971+00:00
-- url     : https://prove2.me/submissions/46f4f6a0-4507-489b-a020-9da64192ab3f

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

def gridExponentsRelative2059d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113560517098, 10113560517101), (10227518773068, 10227518773071), (10341873085343, 10341873085346),
  (10456621791287, 10456621791290), (10571763247811, 10571763247814), (10687295830991, 10687295830994), (10803217935711, 10803217935714),
  (10919527975302, 10919527975305), (11036224381195, 11036224381198), (11153305602588, 11153305602591), (11270770106114, 11270770106117),
  (11388616375523, 11388616375526), (11506842911366, 11506842911369), (11625448230695, 11625448230698), (11744430866764, 11744430866767),
  (11863789368741, 11863789368744), (11983522301424, 11983522301427), (12103628244968, 12103628244971), (12224105794616, 12224105794619),
  (12344953560434, 12344953560437), (12466170167059, 12466170167062), (12587754253450, 12587754253453), (12709704472639, 12709704472642),
  (12832019491499, 12832019491502), (12954697990507, 12954697990510), (13077738663520, 13077738663523), (13201140217551, 13201140217554),
  (13324901372556, 13324901372559), (13449020861217, 13449020861220), (13573497428739, 13573497428742), (13698329832646, 13698329832649),
  (13823516842583, 13823516842586), (13949057240126, 13949057240129), (14074949818587, 14074949818590), (14201193382833, 14201193382836),
  (14327786749105, 14327786749108), (14454728744840, 14454728744843), (14582018208498, 14582018208501), (14709653989392, 14709653989395),
  (14837634947523, 14837634947526), (14965959953417, 14965959953420), (15094627887966, 15094627887969), (15223637642274, 15223637642277),
  (15352988117502, 15352988117505), (15482678224720, 15482678224723), (15612706884761, 15612706884764), (15743073028078, 15743073028081),
  (15873775594603, 15873775594606), (16004813533608, 16004813533611), (16136185803576, 16136185803579), (16267891372062, 16267891372065),
  (16399929215567, 16399929215570), (16532298319412, 16532298319415), (16664997677611, 16664997677614), (16798026292753, 16798026292756),
  (16931383175876, 16931383175879), (17065067346359, 17065067346362), (17199077831797, 17199077831800), (17333413667895, 17333413667898),
  (17468073898356, 17468073898359), (17603057574770, 17603057574773), (17738363756512, 17738363756515), (17873991510631, 17873991510634),
  (18009939911754, 18009939911757), (18146208041981, 18146208041984), (18282794990789, 18282794990792), (18419699854931, 18419699854934),
  (18556921738347, 18556921738350), (18694459752063, 18694459752066), (18832313014105, 18832313014108), (18970480649407, 18970480649410),
  (19108961789721, 19108961789724), (19247755573532, 19247755573535), (19386861145971, 19386861145974), (19526277658734, 19526277658737),
  (19666004269993, 19666004269996), (19806040144322, 19806040144325), (19946384452616, 19946384452619), (20087036372007, 20087036372010),
  (20227995085794, 20227995085797), (20369259783365, 20369259783368), (20510829660121, 20510829660124), (20652703917405, 20652703917408),
  (20794881762430, 20794881762433), (20937362408205, 20937362408208), (21080145073471, 21080145073474), (21223228982630, 21223228982633),
  (21366613365676, 21366613365679), (21510297458131, 21510297458134), (21654280500982, 21654280500985), (21798561740612, 21798561740615),
  (21943140428741, 21943140428744), (22088015822362, 22088015822365), (22233187183684, 22233187183687), (22378653780065, 22378653780068),
  (22524414883960, 22524414883963), (22670469772859, 22670469772862), (22816817729233, 22816817729236), (22963458040473, 22963458040476),
  (23110389998839, 23110389998842), (23257612901403, 23257612901406), (23405126049999, 23405126050002), (23552928751164, 23552928751167),
  (23701020316093, 23701020316096), (23849400060582, 23849400060585), (23998067304982, 23998067304985), (24147021374144, 24147021374147),
  (24296261597378, 24296261597381), (24445787308397, 24445787308400), (24595597845273, 24595597845276), (24745692550393, 24745692550396),
  (24896070770408, 24896070770411), (25046731856188, 25046731856191), (25197675162784, 25197675162787), (25348900049373, 25348900049376),
  (25500405879226, 25500405879229), (25652192019657, 25652192019660), (25804257841984, 25804257841987), (25956602721489, 25956602721492),
  (26109226037373, 26109226037376), (26262127172719, 26262127172722), (26415305514452, 26415305514455), (26568760453298, 26568760453301),
  (26722491383746, 26722491383749), (26876497704013, 26876497704016), (27030778815999, 27030778816002), (27185334125259, 27185334125262),
  (27340163040961, 27340163040964)
]

def supportGridRelative2059d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2059d640n128[i.val]!⟩

theorem supportGridValidRelative2059d640n128 : supportGridRelative2059d640n128.Valid (2059/1419:ℚ) (2059/1419:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1029/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1202757101239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (104196015513/625000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6202757101239/5000000000000 : ℝ) ^ (1029/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6202757101239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1029/320:ℚ)) ⟨6202757101239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7036325225343/5000000000000 : ℝ) ^ (1029/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7036325225343/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1029/320:ℚ)) ⟨7036325225343, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1029/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(20039543/17150000:ℚ),(49250977/21437500:ℚ),(709413/1000000:ℚ),(1202757101239/5000000000000:ℚ),(104196015513/625000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560540_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002827/10000000000000:ℚ),(66809/100000000:ℚ),(155099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_0_valid : cap_relativeHlawka320Band0BoxCap560540_0.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_0) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(671385079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(671385079/5000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002827/10000000000000:ℚ),(155099/50000000:ℚ),(155099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_1_valid : cap_relativeHlawka320Band0BoxCap560540_1.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_1) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996957640327/10000000000000:ℚ),(553587/100000000:ℚ),(31017/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_2_valid : cap_relativeHlawka320Band0BoxCap560540_2.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_2) (p:=(1029/320:ℚ)) (caps:=![⟨(671385079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(671385079/5000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996957640327/10000000000000:ℚ),(553587/100000000:ℚ),(66803/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_3_valid : cap_relativeHlawka320Band0BoxCap560540_3.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_3) (p:=(1029/320:ℚ)) (caps:=![⟨(671385079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(671385079/5000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993915876759/10000000000000:ℚ),(8649/1562500:ℚ),(8649/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_4_valid : cap_relativeHlawka320Band0BoxCap560540_4.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_4) (p:=(1029/320:ℚ)) (caps:=![⟨(671385079/5000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(671385079/5000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994372395729/2000000000000:ℚ),(77483/25000000:ℚ),(64031/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_5_valid : cap_relativeHlawka320Band0BoxCap560540_5.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_5) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000783/2500000000000:ℚ),(155099/50000000:ℚ),(1435719/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_6_valid : cap_relativeHlawka320Band0BoxCap560540_6.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_6) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994372395729/2000000000000:ℚ),(64031/2500000:ℚ),(77483/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_7_valid : cap_relativeHlawka320Band0BoxCap560540_7.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_7) (p:=(1029/320:ℚ)) (caps:=![⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000783/2500000000000:ℚ),(1435719/100000000:ℚ),(155099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_8_valid : cap_relativeHlawka320Band0BoxCap560540_8.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_8) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2492965494533/2500000000000:ℚ),(64031/2500000:ℚ),(717247/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_9_valid : cap_relativeHlawka320Band0BoxCap560540_9.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_9) (p:=(1029/320:ℚ)) (caps:=![⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000783/2500000000000:ℚ),(1435719/100000000:ℚ),(1435719/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_10_valid : cap_relativeHlawka320Band0BoxCap560540_10.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_10) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560540_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492965494533/2500000000000:ℚ),(717247/50000000:ℚ),(64031/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560540_11_valid : cap_relativeHlawka320Band0BoxCap560540_11.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560540_11) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(115877959847/10000000000000:ℚ),(115877959847/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560540 : ChartReplay 128 100 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2059d640n128 (by decide) (2059/1419:ℚ) 420679749042361206796227114755858048685854175265394261193447349418087673487847083169171174135331074170100790136229061678102536821426105341000505028222919285921619313680824504466227255511220353112411605694280660516578615681042109197979832432335744362942909675338786491893183236773712286875672971094274647885405486051477377273242942910103603781887112074233189968887224196903181290117565015651999938313905283280177748474638079474135592198931075096850611863827001624170503424816184077963653800226356533285228192544476435233698183308279730278032892017544492546791355993559971105308870131921402507429922360986174238409338761111478270757016841695034565523041770711191742502650516843333998772813459715390457655632139256844547148141324618120734959591565423084473146311928765115680440196124868892942723073654451824159544066962375055984452685016647174350258999319890342471083010836465056439235946839880452370256137214236281870682583170446504537080718818058092220955653929801721188702068339829721370000907009115252371804511799289157023256283421030479545551244805896774474421910513057293205458261539663662393699843672392674616770961494286564484595333640418656263570963061164537892598507095348290069877583307909398931089739656018645767779432885293598160667245592007728551344874461157092611406452154590267919006406606544913989262057035966511762853559720322772754303331725138714821319371756277347035351618623782061313879787449039866462980437324921089683119090449556096122273411121638962670025470420944996787773913313367294645783302279087318126015566782988758657451973541681798120031784931681299846625088961472819893384962111109739716945662115448067822606666096843420105407986719711185185566755481215689284811221489317073509379616812175848761337264650750772650768440134962524223187721694574242298797772353443053717761773333635010586784921089156264809152700232539464385580647028686937077037573500326446980216206309887633364034133858325305679565600569896691233810506964596453296104422361395832797938356052627114666830646848413886117795080766292679700148534681014475861494242523471696750681988155355991602107720814757094765885532413277721171048298844438046918044929196478845762659578118910670098381050194016929715785198433742855985820724283837318311362616920503221776413808388090948890970312527191677161902205121030232268000551317207485600251674229245236097728801895102964515244886168288698609888269720939695675639923024025470045949616299474109477326197103394793967467750093078528759239201200162030012764459836152008415732319308376601176221560989829011591526568143594524537295581799501728215556201166983549516 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560540_0,cap_relativeHlawka320Band0BoxCap560540_1,cap_relativeHlawka320Band0BoxCap560540_2,cap_relativeHlawka320Band0BoxCap560540_3,cap_relativeHlawka320Band0BoxCap560540_4,cap_relativeHlawka320Band0BoxCap560540_5,cap_relativeHlawka320Band0BoxCap560540_6,cap_relativeHlawka320Band0BoxCap560540_7,cap_relativeHlawka320Band0BoxCap560540_8,cap_relativeHlawka320Band0BoxCap560540_9,cap_relativeHlawka320Band0BoxCap560540_10,cap_relativeHlawka320Band0BoxCap560540_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560540_0 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482195737333603676739143550328431434281931802299622569120308086344833921332423650706537366549231427106691579396685529875119798084602251451443443009971060590971387098964890896108434118258556850528399407487526261327352060950666312448471016383516801 (-343915709852881579653999/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_1 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482263954246883891655068802152228596101366502283673752640804822345804298595330448406415809158028507355919233313258636793416331782828666774902018911507489814499114284823510955015855453601315350188140058132963383351804113215482626199606286907416705 (-687844891232909394753999/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_2 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482307634950805636663244598269297549144349894463410666880958296975723748943185062715657214793744307355844766606677185455335823498999857243655242827372140221373804609459931945690489736758595570985781089408333164565120234087150815814815628788789506 (-687853533921782052191499/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_3 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482095274319277240319620084395159455019544588175910179202437076018367091705333309286645999632331636024625012493565178527913276460109758176243732256389116976705388645296312599814419993619994845814786262364130576467487423753661772970316661806239875 (-343905785539726702597749/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_4 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482303206972470630238199073417247721576937090332614142197412477599438935003609380285708243232049536361743429548557403953401264196733260788534979240886431116711869131564874531865325902946785442430698751465147659300283158849241373003123021400011012 (-687852644843128102691499/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_5 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482135074030423150608051197546495677169080340424390531408614074609173023629267865061091155965345426755618389387974059429827115825549449625995745033689008290735497183905964663892991021984237662476377305386864205770678798513931047066272068941308035 (-687819434697787302903999/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_6 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482307530763079665040151900143419055543851198097376362310532782341492310191678845705394129858087122888535857876202225355788666905246606871144252148776301308817419549936019543609147355631566303891352162774279432106753647796414114259107575867928836 (-687853490368835297741499/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_7 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482172060672980221968183006393715153695848526057874296653427680778368079621029623803085742438338085363018825974770802191468043996011147323276151812630662414410199562779892421246104014394815770316614960827903327796748765153843137773278588498575491 (-343913370687895576616499/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_8 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482397757333374698947188223428349660030064949964099767750367058295440278950241687214548712871930473645288241513941138888369207812712274926411538345776068538297760642781152674746305777866656150493326673712399627303777836163926331324804210282754308 (-13757426298543210921/3430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_9 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3477954489450321303964850044166263247481482953249216642088325190511976117252187147008063646018110530258147263563605004424897619963461754549300314611036441074893179124383427932082423778487213481634521425234129127681436639268155834801090495426621697 (-137398730479195901995773/34300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_10 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3475187706258509352619456932966703864536969970764935009418321389051518838400688792673580103489531127107308957568838526398859225308080690413897669825213267320555061160442796100896314386493830307073422669811401919016237751237955823586481301463527681 (-686447134232443585040283/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_11 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3481790968019982626617016723722032357864871935696954547463504237790883097426327911924285718208815349553310237237722591988474176635724059858009308256402091694560628201880968304016229393816116236292824402825348179323462157245312573999365279488790656 (-687751466242895380353999/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_12 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3473437300376015511536443220294042611053986292808910927770853154896066045076207109504007180965159658410767469265698917218777430534655352779109020584103659226355629015316032624335193165409800273949894876103162396401775686330822506145304283043393664 (-68610137476490531965773/17150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_13 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3482098425997973601168770904151075192004065984180067963218707972621357628901276254986124680699124024507181314169706911853202164791297240145498891767066617420467314898762801407129489547345436399509707793249745513879920987409537531767648810069684488 (-42988262137468128396723/10718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_14 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3481771719337694163431307202651154313545202838390530900269435096575187299156260578177731959725654803002643860729112215676616964732185261156627449507890599273315617899312408670580333265790005367139093655720760604523670695342552830536397015010537736 (-42984228708844339146723/10718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_15 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3481399300312845313326463910105275519162953427452457411333231413603725326821245796582206829604660716040081939782764885221671314469223645384501343302565802308820376512735499586873245863704175835294074816732386059824584890586731103031122558660915330 (-687674110582631205043569/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_16 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3474641371872847185315607380369573929870884356458653818911298310072065591581509453642418443653464445663535709789611565972919782020565464483421062301750556530757940977930664742847359956081446478618338578323794750125878181993106877865520924209676418 (-137267842103229236965773/34300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_17 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3476635056094415505312382565129563666956853688527784362143421509019805512909044095530502329770631648746124000645261303365652620321533752427558360963332056207063287651505375140893281355167915965629442004489003078160812427025854502437158393247391874 (-171683256183737690239713/42875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560540_18 : ReplayLeaf 100 12 := (decodeReplayLeaf 16 3479388946055194166044690989657140770715374316995259340598759454789722439661207414226387016718573828353425164886181258073330076537052209755779116157043549887959718679733051678944786929379192693805892821340857803888662130502720001502181917539836034 (-85909623500617413184071/21437500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560540 : ChartTree 100 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560540_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560540_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560540_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560540_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560540_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560540_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560540_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560540_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560540_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560540_14))
    (.split 1 true
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560540_15)
          (.leaf leaf_relativeHlawka320Band0BoxCap560540_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560540_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560540_18))

private def supportIndex_relativeHlawka320Band0BoxCap560540 {n : ℕ} (start : ℕ) (h : start+n≤100)
    (j : Fin n) : Fin 100 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560540_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560540.support (supportIndex_relativeHlawka320Band0BoxCap560540 0 (by decide) j)).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560540_through100 : ∀ j : Fin 36, ((model_relativeHlawka320Band0BoxCap560540.support (supportIndex_relativeHlawka320Band0BoxCap560540 64 (by decide) j)).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560540 : ∀ j, ((model_relativeHlawka320Band0BoxCap560540.support j).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560540 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560540_through64 a
    rwa [hEq] at hValid
  by_cases ht100 : j.val<100
  · let a : Fin 36 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560540 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560540_through100 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560540_0_valid : leaf_relativeHlawka320Band0BoxCap560540_0.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560540_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_1_valid : leaf_relativeHlawka320Band0BoxCap560540_1.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560540_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_2_valid : leaf_relativeHlawka320Band0BoxCap560540_2.Valid model_relativeHlawka320Band0BoxCap560540 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560540_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_3_valid : leaf_relativeHlawka320Band0BoxCap560540_3.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560540_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_4_valid : leaf_relativeHlawka320Band0BoxCap560540_4.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560540_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_5_valid : leaf_relativeHlawka320Band0BoxCap560540_5.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560540_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_6_valid : leaf_relativeHlawka320Band0BoxCap560540_6.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560540_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_7_valid : leaf_relativeHlawka320Band0BoxCap560540_7.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560540_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_8_valid : leaf_relativeHlawka320Band0BoxCap560540_8.Valid model_relativeHlawka320Band0BoxCap560540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560540_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_9_valid : leaf_relativeHlawka320Band0BoxCap560540_9.Valid model_relativeHlawka320Band0BoxCap560540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560540_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_10_valid : leaf_relativeHlawka320Band0BoxCap560540_10.Valid model_relativeHlawka320Band0BoxCap560540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560540_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_11_valid : leaf_relativeHlawka320Band0BoxCap560540_11.Valid model_relativeHlawka320Band0BoxCap560540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560540_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_12_valid : leaf_relativeHlawka320Band0BoxCap560540_12.Valid model_relativeHlawka320Band0BoxCap560540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560540_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_13_valid : leaf_relativeHlawka320Band0BoxCap560540_13.Valid model_relativeHlawka320Band0BoxCap560540 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560540_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_14_valid : leaf_relativeHlawka320Band0BoxCap560540_14.Valid model_relativeHlawka320Band0BoxCap560540 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560540_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_15_valid : leaf_relativeHlawka320Band0BoxCap560540_15.Valid model_relativeHlawka320Band0BoxCap560540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560540_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_16_valid : leaf_relativeHlawka320Band0BoxCap560540_16.Valid model_relativeHlawka320Band0BoxCap560540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560540_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_17_valid : leaf_relativeHlawka320Band0BoxCap560540_17.Valid model_relativeHlawka320Band0BoxCap560540 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560540_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560540_18_valid : leaf_relativeHlawka320Band0BoxCap560540_18.Valid model_relativeHlawka320Band0BoxCap560540 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560540_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560540 : tree_relativeHlawka320Band0BoxCap560540.Valid model_relativeHlawka320Band0BoxCap560540 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560540_0_valid,leaf_relativeHlawka320Band0BoxCap560540_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560540_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560540_3_valid,leaf_relativeHlawka320Band0BoxCap560540_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560540_5_valid,leaf_relativeHlawka320Band0BoxCap560540_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560540_7_valid,leaf_relativeHlawka320Band0BoxCap560540_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560540_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560540_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560540_11_valid,leaf_relativeHlawka320Band0BoxCap560540_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560540_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560540_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560540_15_valid,leaf_relativeHlawka320Band0BoxCap560540_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560540_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560540_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560540 (p : ℝ) (hpa : (1029/320 : ℝ)≤p) (hpb : p≤(2059/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (20039543/17150000 : ℝ) (49250977/21437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560540.orders model_relativeHlawka320Band0BoxCap560540.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560540,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560540.orders model_relativeHlawka320Band0BoxCap560540.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560540.orders model_relativeHlawka320Band0BoxCap560540.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560540.caps j).Valid (1029/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560540_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560540.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560540.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560540,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560540.signs i (model_relativeHlawka320Band0BoxCap560540.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560540 p (1029/320 : ℝ) (2059/640:ℚ) (2059/1419:ℚ) supportGridRelative2059d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2059d640n128,support_relativeHlawka320Band0BoxCap560540,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560540 valid_relativeHlawka320Band0BoxCap560540
private def cap_relativeHlawka320Band0BoxCap560541_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000002827/10000000000000:ℚ),(155099/50000000:ℚ),(66809/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560541_2_valid : cap_relativeHlawka320Band0BoxCap560541_2.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560541_2) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560541_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996957640327/10000000000000:ℚ),(31017/10000000:ℚ),(553587/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560541_4_valid : cap_relativeHlawka320Band0BoxCap560541_4.Valid (1029/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560541_4) (p:=(1029/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(671385079/5000000000000:ℚ)⟩,⟨(12473871349/10000000000000:ℚ),(12473871349/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560541 : ChartReplay 128 172 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2059d640n128 (by decide) (2059/1419:ℚ) 3815957909641346127632898377499910400313209611265342429816279860007944278034354517909222943035313646689588392142420717046997440889340909408750694059973597608216545648035198832367843967914058871432542986750451302898169451688936772839719388320267536584483948062120569614756494488788457919569225046096746011923473485429415025587683509125188709708126128295016289984361865642884740306999931994730259641990784223911693368678994361355655390652188809469861847584134557066294693379485695147660402930347710829551340254590896142103799060820058562088072130217417882027345365361097880620848715871145090477270325157661427758881564644780704722211539978761246829440321814674946874688788985736912698976244411760587818767135718000462566269665823372675776051181341604432696761562703465936779454591797832269790157393173768999549692716462733213753328364453340718195712650379826150636996093365501939338048715940312533177170288786648754015157191392017694572314638057822719010781567731228392117146174601161602271542025878967285161098419272795684421993702765338575394562673258474593867981487332554386927181907207323343980790610556795030645025654688114707960917745989806002037383382364832913405398923923343317005753214112204116897240852968694608781179215336484741331284866184311917124896671608366902641153300703059856334169329680163953691097647888012613916372395202590200149187572417177307792203034687673328681600972524595296975634589456469152361511361083623525858205819731189401436468077939982645854118916617741268487622164003619419252435283181115758721775019150521283966309963991494001775825025122825636885557696685883850095410624488740774813725160843364400335606525479274799986602838826569582732456975334396478315418327119383449239569990056627728085379470028448945071629201805255397678344706139043166276583460956323121512897851848868511477596411720566899805525991866734567889765782697383964367161346791968128626151786611146361023746385361438030063224303137007186536536022653115266716120865393771641528912932899844668582501891165948823099225058432881982749872889655620794014881492494979898351615682035062457649741465286597779848603244177024922929854658518409734246814303262521645941043363832429234092162627232548596504900073690447679710435750968629093997041157134188568091124251106881132387211527547144737647683185446009088246403018315372533512015091226951465279960702431991454307307390488844560234043496129047083191967468124603375124593845206794265761209557040275951444927782250956451933413897410060524354688850853439719639135127023686709685244443037511547301760698746336995987492876229469794029207428466231843948927965699263867998557041602472043740553245411501550441734651336307158993521780737915507753257355103474562099625505837821789161836967998301188235051105107863482297694050804999694058999543360867736243200610550465013551378453045631518438665797575413882266434136580412639982843494778163358240357932767474852166827749807781504109856422429189421592586436898210836713268467509727693414662419029261104685026255324345309611259693498109273487642979858498315994010823243796757875198509064182598232396404151222917228116393866273601366081853682407558518718581546082708276779427904676959558634663164111333890194175139701506225354207315807890535915827774750069855609307296366213952138668833969638735605669291434435184410711012560944500408261592740274391493163376650512501738083667200338325735093759044193295007243831121699210905870769728487351681042938860421740320737326161022316489049997324932475484693531805122450868012360029957686169679579152139844327866653230920769119764332428449250205069922814787442894960389993772330558551157964398722063562126351163251118253214216146131925636236973614508295206148318743248266719522800199246693834687284980103331773945198002406060884841103474644463958519913791808698226058014040412074258710905420020555329732875908687468922630930147219817657242448550848729841623502217746293169378289273067221611179194789298529397635576559521205280616074534236161230863330672037891423878473035098022988506357866801327318657497730741723103303282480705150930327878816519438415270070264865976421519597959787184159351445382587225015535403691614650522078845929006866830154130859932826864208983663701176244322045216537142795876756004661169397049689482810462533767998624404280654427728429842629594144877104931925649433992363122381412881253552939113031455044441772907959135256594112114504451385552111163160073916374282663497873386955159092379767513993179561528393 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560540_0,cap_relativeHlawka320Band0BoxCap560540_1,cap_relativeHlawka320Band0BoxCap560541_2,cap_relativeHlawka320Band0BoxCap560540_2,cap_relativeHlawka320Band0BoxCap560541_4,cap_relativeHlawka320Band0BoxCap560540_3,cap_relativeHlawka320Band0BoxCap560540_4,cap_relativeHlawka320Band0BoxCap560540_5,cap_relativeHlawka320Band0BoxCap560540_7,cap_relativeHlawka320Band0BoxCap560540_8,cap_relativeHlawka320Band0BoxCap560540_9,cap_relativeHlawka320Band0BoxCap560540_11,cap_relativeHlawka320Band0BoxCap560540_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560541_0 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482334359102399718084638288497369361931122786860044106626913875059784358645871776900760269088365794898113592120499012637177158234371651108413624662321848850865389397323617281647552463928327104350812512576722997312880275305775936771466678788472961 (-1375717596091648563/343000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_1 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482243846015859244798053020492802979468071267186404205379421461787153696123825093371828127905179404359461980934308546054643412692908672446574796499925077287413164859567159928119669707187021741432289966436542848642397402160411306272979152165941377 (-343920457089120234397749/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_2 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482313339228777420044316317826341158280405678481153807317441538898583399352905010930104885853114714801890087696638783273475706762728696927238894524037877806925192588940725292165757629487914604897812802392380066321103104113460193691527371412082817 (-13757092846560144873/3430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_3 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482365901936298608117756145365531133815185928038775512982741962106212954568590072973256500199146308200604727957499913683228088424810334921255866109906740397795379527978795193027545628107591822942452965732119608016096725481471150974766734580412675 (-343932523261891787647749/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_4 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482127494373391939856741283948092552844289310851593622257733793137068737812974981262584580955813708605693581090155889743993395998017704080614811915092617682501242419813773101949552182872380476832799963226751286172193227082972509672850208035426435 (-3439089607485381243/857500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_5 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482308911250442679768394591591455480816552762965689147317896933321044010024510130730774971858143724737775768233506378528059625398785569665875466802955066487484287556950454088832584744993100424665218249695067494036896780063359595133932270258254086 (-687853775089247676569883/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_6 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482249993091665155722677847445672080929857730463354355928740655187813373985806858363463348946327957607087780316912025638055816056297706651343392230480559983681705710271786649738743682012295997606967912598965766084305997341605725035629809315065987 (-687842117221586090553999/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_7 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482389708831578417502238349192652346672605980699276059661845530669743720176270222248638737649738013320323270900861171594217276715500759965333153784588629177362723781982623870489595158844877370053107592560875564446737333811404772011937201221824774 (-687869732527430759557383/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_8 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482101291160425362089739943739340480854889416998972195644227144010039350185603335615857704981345483264561483515501697482244025285108778903622695413537819679600059340955607420078874155938165728087718238530462766844580606045695789599134447725834371 (-687812772442827091474497/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_9 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482226316431041735368029813032855508371319099561910285288783486122706585366036960729587003055488553473483137712479030915114415513613200589319376450670136654581203061733977119273398486126060780845819664273080571736516406390494898024762959129890947 (-343918728324983918780691/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_10 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482132104680245900498113815213119857396353705610266722230366495895396250771148957678951634257041085096473991512185583033508860774287856538549162623873149417876543459574037808842166753637624491215854357016790948267204550077671199571246912113336451 (-687818840328623938091499/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_11 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482219075384118488013095062964352339264022326226554535103988209515337232960565690547336007585986098354428259540179888650565722120702689084894302542505835675150373949727388761702548038383088246883438183298980141529845618065307866948290691259724038 (-687836011803464951219883/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_12 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482309249860550789201024154399385038824236039724342303895546186609570861125384078899908692206176923472753365103700227556656045708972217931654570810122633594218104629066655567752590440418244700968264040470136759096195662226437813387903549009064198 (-343926913893428362544883/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_13 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3482246919553761896621285807954555444884279107430257042112024762660548931482828419369960512508270640161607827616174999698278333616452084621676499347146279820887789710803147998742832504869468554787253046799035303905888273024523670054972759711183110 (-687841524341563271969883/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_14 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3477451158548364312144986753352950296910350613739013549229795796638754814623471960625335931221551470020887804961591469459097159681108232247572161385907538532190084925936738228020683997324630425095874878325024283285246152863143255907432226403414273 (-21465444190196085538527/5359375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_15 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3481502888958936776167617841504508897969929101264075598744747948691784142451865421162940408738005424693551722586808259774096326603419660297654090717638773904923324199436608710851547939017534652523377144833114552637940469973941349402182567069774081 (-137538912717848109145773/34300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_16 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3477787476526322480181150751093152297406415430500375672653759250768610964222068351318798336987036786821941379010439635529283023692439224944841650648621109268943233630803467694688875852374900816467839026231360904133251245150887551014069654337384705 (-42935040395873874917679/10718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_17 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3481673366124808729660476494641638097364730660518169660679890488965519522544326870358328704501262925846696021128165626260658276600822671022034138888194689740918572771183099496436530738202927819500432799485531659485160263389372245593943925285310592 (-687728225685226501786863/171500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_18 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3480418971956554413441938629952706910802363861953526255536160218484275191771752268298625935171294108505531523445947601735916705224718524496942258681739765206730415062365849266417416753180723564039315706203316491849900156661493299330295555650896000 (-42967528684881539792679/10718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_19 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3478954795802978794603084163638383364554212630144545027799936353811385292435780782520120774335800268143675252137404608525879205877718531741110319612199899038761830160122608890454275738077510176707479654178898954708682222937959184281861700866322560 (-343595616077810202572007/85750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_20 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3481996295980038884764633961613536326771410664393196098211976269317269336926321495598150739226459217397840450301518010463132360816098632019959379826940858813153480532732413104027562660907594635175195514653948599330836559333434411909970911748341890 (-171948005254593229740321/42875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_21 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3481590406648368745988745579786789871252947417821147080858820206772850467977535652044961934520042926511866542987014003313102159933541017537470709104798663675644803761419515072017458381802693438264886570830373470828611696138778497615095746653090056 (-171927962819517258521571/42875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_22 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3481711446738484143984191322206754438012283490065265868758766457082192296204959904701481781723055248063314294476842920068419314239416679415831386912789078322612930073282866322685729369651124734543094816147495724659761443738374231808386879479574658 (-13754715111052229721/3430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_23 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3480114248906358192295269030821833908696003407592092450711389252508255108760044388354777812216748609188497213590208555018365682751613562817264598617408521774844860153523683250870174234196796957514968175559473200927609681614942871247797237107114114 (-137484054930492317095773/34300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_24 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3478202560424769554922472933891297510947723333270797745821757838567783018817065744165008214679198541084600487904923181117552531348531231131782195959917457122253410646214066552152594078325832441447852104971094602004426296502181265868337322690740354 (-171760663750298686759071/42875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560541_25 : ReplayLeaf 172 13 := (decodeReplayLeaf 16 3480025793527397668837508747037468420167438924867057788423993262328667363595697507731304112853185842917038706084253595547610674576307106567908121238921995449459094092378401620668822705725997037978624663621133817190625461885992618951037911436390668 (-13748055775885523163/3430000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560541 : ChartTree 172 13 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560541_0)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560541_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560541_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560541_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560541_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560541_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560541_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560541_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560541_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560541_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560541_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560541_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560541_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560541_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560541_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560541_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560541_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560541_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560541_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560541_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560541_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560541_21)))
      (.split 1 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560541_22)
          (.leaf leaf_relativeHlawka320Band0BoxCap560541_23))
        (.leaf leaf_relativeHlawka320Band0BoxCap560541_24)))
    (.leaf leaf_relativeHlawka320Band0BoxCap560541_25)

private def supportIndex_relativeHlawka320Band0BoxCap560541 {n : ℕ} (start : ℕ) (h : start+n≤172)
    (j : Fin n) : Fin 172 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560541_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560541.support (supportIndex_relativeHlawka320Band0BoxCap560541 0 (by decide) j)).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560541_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560541.support (supportIndex_relativeHlawka320Band0BoxCap560541 64 (by decide) j)).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560541_through172 : ∀ j : Fin 44, ((model_relativeHlawka320Band0BoxCap560541.support (supportIndex_relativeHlawka320Band0BoxCap560541 128 (by decide) j)).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560541 : ∀ j, ((model_relativeHlawka320Band0BoxCap560541.support j).witness).Valid supportGridRelative2059d640n128 (2059/1419:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560541 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560541_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560541 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560541_through128 a
    rwa [hEq] at hValid
  by_cases ht172 : j.val<172
  · let a : Fin 44 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560541 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560541_through172 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560541_0_valid : leaf_relativeHlawka320Band0BoxCap560541_0.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560541_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_1_valid : leaf_relativeHlawka320Band0BoxCap560541_1.Valid model_relativeHlawka320Band0BoxCap560541 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560541_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_2_valid : leaf_relativeHlawka320Band0BoxCap560541_2.Valid model_relativeHlawka320Band0BoxCap560541 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560541_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_3_valid : leaf_relativeHlawka320Band0BoxCap560541_3.Valid model_relativeHlawka320Band0BoxCap560541 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560541_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_4_valid : leaf_relativeHlawka320Band0BoxCap560541_4.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560541_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_5_valid : leaf_relativeHlawka320Band0BoxCap560541_5.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560541_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_6_valid : leaf_relativeHlawka320Band0BoxCap560541_6.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560541_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_7_valid : leaf_relativeHlawka320Band0BoxCap560541_7.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560541_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_8_valid : leaf_relativeHlawka320Band0BoxCap560541_8.Valid model_relativeHlawka320Band0BoxCap560541 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560541_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_9_valid : leaf_relativeHlawka320Band0BoxCap560541_9.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560541_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_10_valid : leaf_relativeHlawka320Band0BoxCap560541_10.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560541_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_11_valid : leaf_relativeHlawka320Band0BoxCap560541_11.Valid model_relativeHlawka320Band0BoxCap560541 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560541_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_12_valid : leaf_relativeHlawka320Band0BoxCap560541_12.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560541_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_13_valid : leaf_relativeHlawka320Band0BoxCap560541_13.Valid model_relativeHlawka320Band0BoxCap560541 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560541_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_14_valid : leaf_relativeHlawka320Band0BoxCap560541_14.Valid model_relativeHlawka320Band0BoxCap560541 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560541_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_15_valid : leaf_relativeHlawka320Band0BoxCap560541_15.Valid model_relativeHlawka320Band0BoxCap560541 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560541_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_16_valid : leaf_relativeHlawka320Band0BoxCap560541_16.Valid model_relativeHlawka320Band0BoxCap560541 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560541_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_17_valid : leaf_relativeHlawka320Band0BoxCap560541_17.Valid model_relativeHlawka320Band0BoxCap560541 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560541_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_18_valid : leaf_relativeHlawka320Band0BoxCap560541_18.Valid model_relativeHlawka320Band0BoxCap560541 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560541_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_19_valid : leaf_relativeHlawka320Band0BoxCap560541_19.Valid model_relativeHlawka320Band0BoxCap560541 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560541_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_20_valid : leaf_relativeHlawka320Band0BoxCap560541_20.Valid model_relativeHlawka320Band0BoxCap560541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560541_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_21_valid : leaf_relativeHlawka320Band0BoxCap560541_21.Valid model_relativeHlawka320Band0BoxCap560541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560541_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_22_valid : leaf_relativeHlawka320Band0BoxCap560541_22.Valid model_relativeHlawka320Band0BoxCap560541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560541_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_23_valid : leaf_relativeHlawka320Band0BoxCap560541_23.Valid model_relativeHlawka320Band0BoxCap560541 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560541_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_24_valid : leaf_relativeHlawka320Band0BoxCap560541_24.Valid model_relativeHlawka320Band0BoxCap560541 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560541_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560541_25_valid : leaf_relativeHlawka320Band0BoxCap560541_25.Valid model_relativeHlawka320Band0BoxCap560541 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560541) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560541_25 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560541 : tree_relativeHlawka320Band0BoxCap560541.Valid model_relativeHlawka320Band0BoxCap560541 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560541_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560541_1_valid,leaf_relativeHlawka320Band0BoxCap560541_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560541_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560541_4_valid,leaf_relativeHlawka320Band0BoxCap560541_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560541_6_valid,leaf_relativeHlawka320Band0BoxCap560541_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560541_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560541_9_valid,leaf_relativeHlawka320Band0BoxCap560541_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560541_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560541_12_valid,leaf_relativeHlawka320Band0BoxCap560541_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560541_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560541_15_valid,leaf_relativeHlawka320Band0BoxCap560541_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560541_17_valid,leaf_relativeHlawka320Band0BoxCap560541_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560541_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560541_20_valid,leaf_relativeHlawka320Band0BoxCap560541_21_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560541_22_valid,leaf_relativeHlawka320Band0BoxCap560541_23_valid⟩,leaf_relativeHlawka320Band0BoxCap560541_24_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560541_25_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560541 (p : ℝ) (hpa : (1029/320 : ℝ)≤p) (hpb : p≤(2059/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (20039543/17150000 : ℝ) (49250977/21437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560541.orders model_relativeHlawka320Band0BoxCap560541.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560541,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560541.orders model_relativeHlawka320Band0BoxCap560541.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560541.orders model_relativeHlawka320Band0BoxCap560541.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560541.caps j).Valid (1029/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560540_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560541_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560541_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560540_10_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560541.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560541.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560541,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560541.signs i (model_relativeHlawka320Band0BoxCap560541.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560541 p (1029/320 : ℝ) (2059/640:ℚ) (2059/1419:ℚ) supportGridRelative2059d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2059d640n128,support_relativeHlawka320Band0BoxCap560541,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560541 valid_relativeHlawka320Band0BoxCap560541
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1029/320 : ℝ)≤p) (hb : p≤(2059/640 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (20039543/17150000 : ℝ) (49250977/21437500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560540 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560541 p ha hb X h he ht

#print axioms solution
