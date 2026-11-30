-- Prove2me | solution 1 for Hlawka330.b1r25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:17:03.17113+00:00
-- url     : https://prove2.me/submissions/cdcd1f0f-a217-4972-ba99-0dff6cec81b5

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

def gridExponentsRelative539d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222943761163, 10222943761166), (10447340260662, 10447340260665), (10673176737878, 10673176737881),
  (10900440733690, 10900440733693), (11129120079006, 11129120079009), (11359202883891, 11359202883894), (11590677527253, 11590677527256),
  (11823532647057, 11823532647060), (12057757131016, 12057757131019), (12293340107747, 12293340107750), (12530270938352, 12530270938355),
  (12768539208406, 12768539208409), (13008134720322, 13008134720325), (13249047486065, 13249047486068), (13491267720213, 13491267720216),
  (13734785833324, 13734785833327), (13979592425605, 13979592425608), (14225678280857, 14225678280860), (14473034360691, 14473034360694),
  (14721651798991, 14721651798994), (14971521896611, 14971521896614), (15222636116298, 15222636116301), (15474986077830, 15474986077833),
  (15728563553349, 15728563553352), (15983360462885, 15983360462888), (16239368870067, 16239368870070), (16496580977995, 16496580977998),
  (16754989125281, 16754989125284), (17014585782244, 17014585782247), (17275363547249, 17275363547252), (17537315143189, 17537315143192),
  (17800433414098, 17800433414101), (18064711321887, 18064711321890), (18330141943210, 18330141943213), (18596718466436, 18596718466439),
  (18864434188732, 18864434188735), (19133282513255, 19133282513258), (19403256946440, 19403256946443), (19674351095386, 19674351095389),
  (19946558665325, 19946558665328), (20219873457195, 20219873457198), (20494289365274, 20494289365277), (20769800374914, 20769800374917),
  (21046400560338, 21046400560341), (21324084082517, 21324084082520), (21602845187110, 21602845187113), (21882678202483, 21882678202486),
  (22163577537775, 22163577537778), (22445537681044, 22445537681047), (22728553197456, 22728553197459), (23012618727545, 23012618727548),
  (23297728985512, 23297728985515), (23583878757595, 23583878757598), (23871062900469, 23871062900472), (24159276339711, 24159276339714),
  (24448514068301, 24448514068304), (24738771145176, 24738771145179), (25030042693815, 25030042693818), (25322323900880, 25322323900883),
  (25615610014885, 25615610014888), (25909896344911, 25909896344914), (26205178259351, 26205178259354), (26501451184698, 26501451184701),
  (26798710604362, 26798710604365)
]

def supportGridRelative539d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative539d160n64[i.val]!⟩

theorem supportGridValidRelative539d160n64 : supportGridRelative539d160n64.Valid (539/379:ℚ) (539/379:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (269/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2289257643269/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (314988357791/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12289257643269/10000000000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12289257643269/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(269/80:ℚ)) ⟨12289257643269, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (433256232257/312500000000 : ℝ) ^ (269/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(433256232257/312500000000:ℚ)) (y:=(3:ℚ)) (p:=(269/80:ℚ)) ⟨433256232257, 312500000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (269/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(137637007/112643750:ℚ),(4906074279/2252875000:ℚ),(720403/1000000:ℚ),(2289257643269/10000000000000:ℚ),(314988357791/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0250_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063/2500000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_0_valid : cap_relativeHlawka330Band1Box0250_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_1_valid : cap_relativeHlawka330Band1Box0250_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999559802177/2000000000000:ℚ),(197339/50000000:ℚ),(43717/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_2_valid : cap_relativeHlawka330Band1Box0250_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_2) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_3_valid : cap_relativeHlawka330Band1Box0250_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_3) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_4_valid : cap_relativeHlawka330Band1Box0250_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_4) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_5_valid : cap_relativeHlawka330Band1Box0250_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_5) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_6_valid : cap_relativeHlawka330Band1Box0250_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_7_valid : cap_relativeHlawka330Band1Box0250_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_7) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_8_valid : cap_relativeHlawka330Band1Box0250_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_8) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0250_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0250_9_valid : cap_relativeHlawka330Band1Box0250_9.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0250_9) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0250 : ChartReplay 64 68 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n64 (by decide) (539/379:ℚ) 68915642114142526266282142756588657277074922256154919034855113677622417720316526862161794920423056003125080521151012946268657291123019557488013677445027152892028571127230666167121983362363773090206251712682662502415443687374514239574554390643455212514750918473328971117656473521504388920883190289045166390782263752298677588897650965102158479356096905777577052993331522590970392779450315519682688852887947226975803743653191216988360104470931158110816291987667044127961268350023133909021760207806826526147987289283199996571885469233100985927818341360663201423601175659691062739806661648232916369726059682415003635192762921195500882142505146482330479666912647660846554299475370388609893956740601709310219500774205982963168019598797449104369813405086811959937202275859359160573121099869140326903853694958357313634139073468750375476587534166043069526863578799784618972291386438442841935078717406826605260901833402811277083774861906901646304092638155551298450608539406545131242854109293195882480849773741277887057493986450418638030751484271167011079263251646236720763951207637357955541716699704978675025235667776534370307892985541968667031466072666249540472846861097098084218174685399102423082012078089511291993475792171560661027632558810414277775562430769238128889430665523376975282806670295357559461004529643673800303707448123400803947554803292371111166747367950771516137292099744137741984238248730995465151634058198441759978254269742685987560259635666773413845880171876317792334523652578565576751731505624245142847770187144809737064709907540805387155901828322218838928223942838162456289488777089754369075806657734645236736177604543915648033230123917895100858944109065819648575244136175934792864604755132861403528843007220982545196909747655295452223503728934507304 j.val
  caps := ![cap_relativeHlawka330Band1Box0250_0,cap_relativeHlawka330Band1Box0250_1,cap_relativeHlawka330Band1Box0250_2,cap_relativeHlawka330Band1Box0250_3,cap_relativeHlawka330Band1Box0250_4,cap_relativeHlawka330Band1Box0250_5,cap_relativeHlawka330Band1Box0250_6,cap_relativeHlawka330Band1Box0250_7,cap_relativeHlawka330Band1Box0250_8,cap_relativeHlawka330Band1Box0250_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0250_0 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3760526187325176699279419269692196019203809300089032969032956549765413454385148306507568442728197685449336738289066399419447613531409417228341664192241927399592526897746942599054369697592941718990606273148567835459020470037164969733076445752713345 (-390310655928889082247/90115000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_1 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3760513111765624772533892198296017927898580404288759739797042939877495351835915507120870776522261092964464418927480618322533711592748802547736172793321671295492294490025386278555424393425256502750444751001356028883071946113351310505871489297174786 (-7806185959098944374166199/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_2 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3760426323390272122010440934187687739444169876675023257946019673270083966300918991318291822646266109155142469213371636792772172519810941728248911974087291572447665737039024626000769319670971124995119772902124607834370188364248589590084512834277634 (-39030029074095471270128487/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_3 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3760541633155484474472775270181120443611303112253736537117108055234802163314073502754090395427237569664716861382591113867893731527086669085060511930643368527147718981083242912521893260321447552279184066710427106512667020168808072278927675662684418 (-48789033090029757957/11264375000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_4 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3754005155726066078202230050455363358273711963913170984372091816474310814156683164850460212441882514028883117970392799346812299182498590642370101229396763376368694442604918553541645087975789533807195481752980704646911212077180813692838103634956417 (-1217605707250805919937761/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_5 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3753097055510487438728790070475237117674733247131822887430383625449329541760401718471364460197513532554258302438452463283849641512491326976634088678023713973785988995886522949662990001381668091467975352214173917542243007113233340955278643470684417 (-38953957574947910848584297/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_6 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3759842533517287466418785083377695112919495883492547302052543741037365667162234869431374844697516535942257522816540046909419549639570647090041956389456331223150480841587386110113981970210212696407485644882552661454731549870662844694900060719599744 (-19511984826453576295774311/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_7 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3754763954930982553962361047093849843576789430217979098044670141262082237390713206726369536641155533522091701912246665593005006814718119284664973285626690004206480446866044070721972560047199869830118525198651723858989018673932725752740105043726597 (-7794251641478055716795973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_8 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3757049677347166062701560421871766107467364425293377550319016634799293627592455749148215327582868907317984145125815644284330077929354731121104287531420867348865730059946471166580008616262832053806038084759772382827011082551519239496796042437218566 (-38994982231246521636735249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_9 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3759503063860631645331003153021780905134417808843868725000393509625716288192876041833952044708480065463691996045362412919078121752379487574582383150814810280124178707939050915512427960818789111567347828824650955540427392573521964226603414091878662 (-39020446949069943531285249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_10 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3759572166369578608185928395603444356184618055506760935144143760220219122219506403451097473130989622458303158652661502237586780672991001276758115522187481510911854517980571340544939951696986350275503081621549701056739362338086358325032960705122434 (-39021162968338736107746897/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_11 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3754152346935285630065343903376467834031230909564604587981082885295815509847557047174779083522824480454043769869775882501109032365833457542091400068305044355561711257121813560812561417768260447638372240314049096900067493677779953193090137561383042 (-4870613762975609976629121/1126437500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_12 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3756054945037822730221043187550820994003306887991490082903042465473706024569581438939390408260695198079222605208847215189327618481020236540557754778538482614125516843027990781283474557113709189436331464490029086157898340477114791743349515341435010 (-304567638509778882727053/70402343750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0250_13 : ReplayLeaf 68 10 := (decodeReplayLeaf 16 3756606358575104984380458693165961402527847181047310105101483543085417320131585899847770060870160972627181159780889008061898724316943531101497620693365117872076954516209208378229719824513908618635094874093269387761567516490296872150313635997147266 (-38990380786691039080059681/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0250 : ChartTree 68 10 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0250_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0250_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0250_2)
                    (.leaf leaf_relativeHlawka330Band1Box0250_3))))
              (.leaf leaf_relativeHlawka330Band1Box0250_4))
            (.leaf leaf_relativeHlawka330Band1Box0250_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0250_6)
            (.leaf leaf_relativeHlawka330Band1Box0250_7)))
        (.leaf leaf_relativeHlawka330Band1Box0250_8))
      (.leaf leaf_relativeHlawka330Band1Box0250_9))
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0250_10)
          (.leaf leaf_relativeHlawka330Band1Box0250_11))
        (.leaf leaf_relativeHlawka330Band1Box0250_12))
      (.leaf leaf_relativeHlawka330Band1Box0250_13))

private def supportIndex_relativeHlawka330Band1Box0250 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0250_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0250.support (supportIndex_relativeHlawka330Band1Box0250 0 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0250_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band1Box0250.support (supportIndex_relativeHlawka330Band1Box0250 64 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0250 : ∀ j, ((model_relativeHlawka330Band1Box0250.support j).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0250 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0250_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0250 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0250_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0250_0_valid : leaf_relativeHlawka330Band1Box0250_0.Valid model_relativeHlawka330Band1Box0250 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0250_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_1_valid : leaf_relativeHlawka330Band1Box0250_1.Valid model_relativeHlawka330Band1Box0250 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0250_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_2_valid : leaf_relativeHlawka330Band1Box0250_2.Valid model_relativeHlawka330Band1Box0250 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0250_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_3_valid : leaf_relativeHlawka330Band1Box0250_3.Valid model_relativeHlawka330Band1Box0250 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0250_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_4_valid : leaf_relativeHlawka330Band1Box0250_4.Valid model_relativeHlawka330Band1Box0250 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0250_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_5_valid : leaf_relativeHlawka330Band1Box0250_5.Valid model_relativeHlawka330Band1Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0250_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_6_valid : leaf_relativeHlawka330Band1Box0250_6.Valid model_relativeHlawka330Band1Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0250_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_7_valid : leaf_relativeHlawka330Band1Box0250_7.Valid model_relativeHlawka330Band1Box0250 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0250_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_8_valid : leaf_relativeHlawka330Band1Box0250_8.Valid model_relativeHlawka330Band1Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0250_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_9_valid : leaf_relativeHlawka330Band1Box0250_9.Valid model_relativeHlawka330Band1Box0250 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0250_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_10_valid : leaf_relativeHlawka330Band1Box0250_10.Valid model_relativeHlawka330Band1Box0250 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0250_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_11_valid : leaf_relativeHlawka330Band1Box0250_11.Valid model_relativeHlawka330Band1Box0250 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0250_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_12_valid : leaf_relativeHlawka330Band1Box0250_12.Valid model_relativeHlawka330Band1Box0250 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0250_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0250_13_valid : leaf_relativeHlawka330Band1Box0250_13.Valid model_relativeHlawka330Band1Box0250 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0250) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0250_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0250 : tree_relativeHlawka330Band1Box0250.Valid model_relativeHlawka330Band1Box0250 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0250_0_valid,⟨leaf_relativeHlawka330Band1Box0250_1_valid,⟨leaf_relativeHlawka330Band1Box0250_2_valid,leaf_relativeHlawka330Band1Box0250_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0250_4_valid⟩,leaf_relativeHlawka330Band1Box0250_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0250_6_valid,leaf_relativeHlawka330Band1Box0250_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0250_8_valid⟩,leaf_relativeHlawka330Band1Box0250_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0250_10_valid,leaf_relativeHlawka330Band1Box0250_11_valid⟩,leaf_relativeHlawka330Band1Box0250_12_valid⟩,leaf_relativeHlawka330Band1Box0250_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0250 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0250.orders model_relativeHlawka330Band1Box0250.signs := by
    simpa only [model_relativeHlawka330Band1Box0250,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0250.orders model_relativeHlawka330Band1Box0250.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0250.orders model_relativeHlawka330Band1Box0250.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0250.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0250_0_valid
    · exact cap_relativeHlawka330Band1Box0250_1_valid
    · exact cap_relativeHlawka330Band1Box0250_2_valid
    · exact cap_relativeHlawka330Band1Box0250_3_valid
    · exact cap_relativeHlawka330Band1Box0250_4_valid
    · exact cap_relativeHlawka330Band1Box0250_5_valid
    · exact cap_relativeHlawka330Band1Box0250_6_valid
    · exact cap_relativeHlawka330Band1Box0250_7_valid
    · exact cap_relativeHlawka330Band1Box0250_8_valid
    · exact cap_relativeHlawka330Band1Box0250_9_valid
  have hExtra : model_relativeHlawka330Band1Box0250.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0250.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0250,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0250.signs i (model_relativeHlawka330Band1Box0250.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0250 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n64,support_relativeHlawka330Band1Box0250,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0250 valid_relativeHlawka330Band1Box0250
private def cap_relativeHlawka330Band1Box0251_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0251_6_valid : cap_relativeHlawka330Band1Box0251_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0251_6) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0251 : ChartReplay 64 138 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n64 (by decide) (539/379:ℚ) 252237168035788576824288896602384174651568224407682659572204046116524422749120858200874273564112154589845129040174777839279784369684492002604451693850874789610806429225572351345814791242221795395275418324406510570844468576694038835036723692619993446663988869505047579441695564259638568289037497954737734272538828701602773299612065276531207232155056806191932156749574229195628223873188585232402707907115008435219600416775767965774550239265770330695734632383939020979891004482648152628444334083075615920795315371660637441873791283159880996516219031649219857655502101070769390438085130212364332379973641569478861307598801543180474252114094931299408732898869998406746623259692589310226547874333768686618092605231993492718592534092437199802580998917866096493736031922199461877178139545671944004924617754708554827438601746893175449673066736894416001505066572117765962800088502092437784983514704513023310970028309703685955371845627222220740799854000443545628863725104679549156944718977001714908198707388004793482194385163366524647493480173913598876512649730462282040064737929330247511729548813703904740747961309072315043761344715982252898168142127361873428809171830437611639597883962124764579298214979063273494926860610548273677035719545556176531808941283189587871930424636292772673401596060284577492858120761983335495414846369145102367356276797415506956853943740206155921278622850098995701335131357614592814951502561437168671981749060486308155028290370297169584083593714232433174117773287341870019946316257006149800396924133224584593985028823449999092647321728137201071074870714038130273467758834854902294372745472539005323770627024433366962160928345480043655952601499300043616675116924971862804073967584637428917182515123674420467469904371265743121193370961891449642577651063203317001292056214577959008614536620555220503244014499620748680130583550440917303890381372163980586866086929608605527380465840143407259521665388712770241152297592870079208406596797322793800813981852310781807047095449832411678831900844932224237583811666364780751618028509841644223607405460521207555556203008260688250658350165853117274216423553460532617762770609445327995855137031302805884637367385806318540649528663923623110711318882494571559761063518770166194197183487817568721081193705639509425477555605377977921989163409152400163817992711684097428709044143048412796487677207388427925604479743154778581335755341094460110923861674574811771640304510808151405367562602968575473627305644231054851592559034934768149281662179451181597736584684813120147745392651179217574515488177865101132808045397271407812255791566811385506568160950867761006035566511695376010517935359045318727698181231126842869251171594953429554797471524377366300024566958156800211939668756278596851087478780123957981751062238721452551855630724111585187527759752356473671917161827628149907182171868179463717433642169851745275510624052623021844634754286610311645252599049541077023006678250179737952462033230674998801845304573649575789939072397667974867769792619662024878889945744289499173941485347092997825936156914388466442812031522014395036153551693787400749387446902870964889269388786090095644687017160761771043932213762809567446234991707029913637260885741993970828855479824761010473743684801358492354612438017761237903987511588936117816426145918431469698304771605436774746783921195444781276346397730678465819556577161454681986181910423371092174359891398015406943070819240625203106093948978479913209011022761559742292632074823392463766239632446154938637278180700013903790885433579943152651468266864187585890814138524429517183854449097127 j.val
  caps := ![cap_relativeHlawka330Band1Box0250_4,cap_relativeHlawka330Band1Box0250_1,cap_relativeHlawka330Band1Box0250_5,cap_relativeHlawka330Band1Box0250_6,cap_relativeHlawka330Band1Box0250_9,cap_relativeHlawka330Band1Box0250_8,cap_relativeHlawka330Band1Box0251_6,cap_relativeHlawka330Band1Box0250_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0251_0 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759925545087590115372148296659517214608314038349334256672850898240631893248153982116659413645386682387515055759387823570862126699432220391544305783215497564002061522189082135428781930314016153302924952087232490287523918648741586513345187087306881 (-39024831283762942799291271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_1 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759856156062397768885642097358385566500394953230570460181691306527664550721511737269722055019310823100197022392938554986702590186512633596666791090289712530303112382216856910301056221980048677489335615391032110311315802197242364801751326535090305 (-2439006930197530659107571/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_2 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3760087687235420645346133317083648813257694539526848035608951005353337451282669748441038196914943674575407738760145543759762416132805721038054602537846380565268959028017067748609648120047928710371614645312966838899383046150135951428068630989873281 (-39026514374081751152741271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_3 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3760050700592863245354080528887075507285197705169666848581267128281470414204343623996827939009169923525060760462456392377944253388487082868225426369843284772340919706036134112562495440260385920985560431026340055818338500088863743020945961541386369 (-19513065091199303698936257/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_4 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3743082635521832085194302048334139211208701185799402499917502334927657159541823819185898338425834766741384732195841454789644298230227768283472878146504846401343735317957390462710022113855273040941286421977527263235139995318688827331659715149394049 (-777000312339257790189/180230000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_5 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3760257382993351472788005979501980349544982137351504723194521535174613518891780029877855213901433566454523954837800162550531469542444566552932232643923022709998083070925789328483291148739172207168450961545723901293490172834221323504113798981161089 (-7805655038428933247504493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_6 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759247048572113203373520782499198868487946814678271648291071804911932555758949150162497424895845346661008329300339204050439106529538120300830337923804695548762173100574274705830612505264509933782935687412166366171009220418638317977531511092957442 (-39017788386187055565136839/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_7 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3758890987020170483398874779207698719608746394862988809409772346658651907251761283403513246689425125405849693921483600720677896264139820045621884686777703572330096140324875596844187695490717443641514145092602264442575760437488739744569799259607298 (-39014094429491920647938217/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_8 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759839095322345435555159657338871156204151284402908197292042706480411076178164287412761766949988530396830510323395164609925344807002678376626118384559783901621375007329979466988513261528357903890519223098230840316631895935912983850756613014442242 (-39023933989714076200088217/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_9 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759496708409375530134729195550983923406495566499149474398966355580949152455055452890444946823575598300810424546795170894143618332621185625721706817672480260669910576585303662576576124281490465011193065091139401160767018342893001769502164040175874 (-7804076015667023507735973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_10 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3760534027451522039521333632699749858202171079187792482764992771264030049018741458199748257307159410438246873061358523332882771342179283270325968309630939799284878548218340338074405707095206087614813187710113485988126266160123559348756940186865926 (-39031146435680352227591271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_11 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759236265142522931326448172438781821645444844330539742380488408289203958520279109753785226244073074189600291898133436127693534429367208071087234129125748381754547807521936243520332666984373132946342667951857844023342106436092002408461388907905154 (-7803535450563197483615973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_12 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759256920359105439551556793050846907758058775899916112480310390462759771230989191187643858367570129638162512263726636355145251756230408599583303687971149247172638769867130000213805659082716753187861005736245838966578201854082519200646377058488582 (-19508945993511169024573977/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_13 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759239468915081952093018117462017900530330953413122608364747740347843284533783782449048727332847943268186609880257937209887575460678980909523140219566407188512906782509282250882735407736432366119393373088655846881975022105638352895581524609880327 (-19508855306940958706666073/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_14 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759278956063051766086230987255478338043205540541607353322565811425140813446136707819311987955226820156203967459884014275464542887821030519714554194955110906160286900235444985705312923442119030259994639115865721191193359258842293095598695752552706 (-7803624055599314305134027/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_15 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3759183832669657828114790709819464221436489832251898319071392416632025917489233822781814889934434888608243450282355752760281858010572545866339546059148340862895472638195259786285153706804513575906113396758538232791202382513788871365333450477687046 (-39017132815349408124609681/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0251_16 : ReplayLeaf 138 8 := (decodeReplayLeaf 16 3756415590849689312653847923640648370531815618631380245455131518452317813155808077425905360704624783730007391718437552350599328216382825887140974620711597928312245692075583165622806050759391748941601500015909397534192415362152946065866768156872967 (-38988401010946886617359681/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0251 : ChartTree 138 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0251_0)
            (.leaf leaf_relativeHlawka330Band1Box0251_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0251_2)
            (.leaf leaf_relativeHlawka330Band1Box0251_3)))
        (.leaf leaf_relativeHlawka330Band1Box0251_4))
      (.leaf leaf_relativeHlawka330Band1Box0251_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0251_6)
              (.leaf leaf_relativeHlawka330Band1Box0251_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0251_8)
              (.leaf leaf_relativeHlawka330Band1Box0251_9)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0251_10)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0251_11)
              (.leaf leaf_relativeHlawka330Band1Box0251_12))))
        (.leaf leaf_relativeHlawka330Band1Box0251_13))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0251_14)
          (.leaf leaf_relativeHlawka330Band1Box0251_15))
        (.leaf leaf_relativeHlawka330Band1Box0251_16)))

private def supportIndex_relativeHlawka330Band1Box0251 {n : ℕ} (start : ℕ) (h : start+n≤138)
    (j : Fin n) : Fin 138 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0251_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0251.support (supportIndex_relativeHlawka330Band1Box0251 0 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0251_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0251.support (supportIndex_relativeHlawka330Band1Box0251 64 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0251_through138 : ∀ j : Fin 10, ((model_relativeHlawka330Band1Box0251.support (supportIndex_relativeHlawka330Band1Box0251 128 (by decide) j)).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0251 : ∀ j, ((model_relativeHlawka330Band1Box0251.support j).witness).Valid supportGridRelative539d160n64 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0251 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0251_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0251 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0251_through128 a
    rwa [hEq] at hValid
  by_cases ht138 : j.val<138
  · let a : Fin 10 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0251 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0251_through138 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0251_0_valid : leaf_relativeHlawka330Band1Box0251_0.Valid model_relativeHlawka330Band1Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0251_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_1_valid : leaf_relativeHlawka330Band1Box0251_1.Valid model_relativeHlawka330Band1Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0251_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_2_valid : leaf_relativeHlawka330Band1Box0251_2.Valid model_relativeHlawka330Band1Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0251_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_3_valid : leaf_relativeHlawka330Band1Box0251_3.Valid model_relativeHlawka330Band1Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0251_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_4_valid : leaf_relativeHlawka330Band1Box0251_4.Valid model_relativeHlawka330Band1Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0251_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_5_valid : leaf_relativeHlawka330Band1Box0251_5.Valid model_relativeHlawka330Band1Box0251 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0251_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_6_valid : leaf_relativeHlawka330Band1Box0251_6.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0251_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_7_valid : leaf_relativeHlawka330Band1Box0251_7.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0251_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_8_valid : leaf_relativeHlawka330Band1Box0251_8.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0251_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_9_valid : leaf_relativeHlawka330Band1Box0251_9.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0251_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_10_valid : leaf_relativeHlawka330Band1Box0251_10.Valid model_relativeHlawka330Band1Box0251 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0251_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_11_valid : leaf_relativeHlawka330Band1Box0251_11.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0251_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_12_valid : leaf_relativeHlawka330Band1Box0251_12.Valid model_relativeHlawka330Band1Box0251 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0251_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_13_valid : leaf_relativeHlawka330Band1Box0251_13.Valid model_relativeHlawka330Band1Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0251_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_14_valid : leaf_relativeHlawka330Band1Box0251_14.Valid model_relativeHlawka330Band1Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0251_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_15_valid : leaf_relativeHlawka330Band1Box0251_15.Valid model_relativeHlawka330Band1Box0251 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0251_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0251_16_valid : leaf_relativeHlawka330Band1Box0251_16.Valid model_relativeHlawka330Band1Box0251 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0251) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0251_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0251 : tree_relativeHlawka330Band1Box0251.Valid model_relativeHlawka330Band1Box0251 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0251_0_valid,leaf_relativeHlawka330Band1Box0251_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0251_2_valid,leaf_relativeHlawka330Band1Box0251_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0251_4_valid⟩,leaf_relativeHlawka330Band1Box0251_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0251_6_valid,leaf_relativeHlawka330Band1Box0251_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0251_8_valid,leaf_relativeHlawka330Band1Box0251_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0251_10_valid,⟨leaf_relativeHlawka330Band1Box0251_11_valid,leaf_relativeHlawka330Band1Box0251_12_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0251_13_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0251_14_valid,leaf_relativeHlawka330Band1Box0251_15_valid⟩,leaf_relativeHlawka330Band1Box0251_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0251 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0251.orders model_relativeHlawka330Band1Box0251.signs := by
    simpa only [model_relativeHlawka330Band1Box0251,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0251.orders model_relativeHlawka330Band1Box0251.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0251.orders model_relativeHlawka330Band1Box0251.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0251.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0250_4_valid
    · exact cap_relativeHlawka330Band1Box0250_1_valid
    · exact cap_relativeHlawka330Band1Box0250_5_valid
    · exact cap_relativeHlawka330Band1Box0250_6_valid
    · exact cap_relativeHlawka330Band1Box0250_9_valid
    · exact cap_relativeHlawka330Band1Box0250_8_valid
    · exact cap_relativeHlawka330Band1Box0251_6_valid
    · exact cap_relativeHlawka330Band1Box0250_7_valid
  have hExtra : model_relativeHlawka330Band1Box0251.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0251.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0251,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0251.signs i (model_relativeHlawka330Band1Box0251.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0251 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n64,support_relativeHlawka330Band1Box0251,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0251 valid_relativeHlawka330Band1Box0251
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(539/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0250 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0251 p ha hb X h he ht

#print axioms solution
