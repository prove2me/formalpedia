-- Prove2me | solution 1 for Hlawka330.b1r28
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:52.252849+00:00
-- url     : https://prove2.me/submissions/b5d6db22-3ce4-42b8-aecd-5cec75d0f459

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

def gridExponentsRelative539d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111289478647, 10111289478650), (10222943761163, 10222943761166), (10334961223364, 10334961223367),
  (10447340260662, 10447340260665), (10560079287679, 10560079287682), (10673176737878, 10673176737881), (10786631063195, 10786631063198),
  (10900440733690, 10900440733693), (11014604237201, 11014604237204), (11129120079006, 11129120079009), (11243986781504, 11243986781507),
  (11359202883891, 11359202883894), (11474766941849, 11474766941852), (11590677527253, 11590677527256), (11706933227866, 11706933227869),
  (11823532647057, 11823532647060), (11940474403524, 11940474403527), (12057757131016, 12057757131019), (12175379478069, 12175379478072),
  (12293340107747, 12293340107750), (12411637697386, 12411637697389), (12530270938352, 12530270938355), (12649238535792, 12649238535795),
  (12768539208406, 12768539208409), (12888171688212, 12888171688215), (13008134720322, 13008134720325), (13128427062723, 13128427062726),
  (13249047486065, 13249047486068), (13369994773446, 13369994773449), (13491267720213, 13491267720216), (13612865133758, 13612865133761),
  (13734785833324, 13734785833327), (13857028649815, 13857028649818), (13979592425605, 13979592425608), (14102476014360, 14102476014363),
  (14225678280857, 14225678280860), (14349198100808, 14349198100811), (14473034360691, 14473034360694), (14597185957582, 14597185957585),
  (14721651798991, 14721651798994), (14846430802701, 14846430802704), (14971521896611, 14971521896614), (15096924018584, 15096924018587),
  (15222636116298, 15222636116301), (15348657147092, 15348657147095), (15474986077830, 15474986077833), (15601621884754, 15601621884757),
  (15728563553349, 15728563553352), (15855810078204, 15855810078207), (15983360462885, 15983360462888), (16111213719799, 16111213719802),
  (16239368870067, 16239368870070), (16367824943406, 16367824943409), (16496580977995, 16496580977998), (16625636020367, 16625636020370),
  (16754989125281, 16754989125284), (16884639355614, 16884639355617), (17014585782244, 17014585782247), (17144827483939, 17144827483942),
  (17275363547249, 17275363547252), (17406193066401, 17406193066404), (17537315143189, 17537315143192), (17668728886878, 17668728886881),
  (17800433414098, 17800433414101), (17932427848745, 17932427848748), (18064711321887, 18064711321890), (18197282971667, 18197282971670),
  (18330141943210, 18330141943213), (18463287388529, 18463287388532), (18596718466436, 18596718466439), (18730434342454, 18730434342457),
  (18864434188732, 18864434188735), (18998717183952, 18998717183955), (19133282513255, 19133282513258), (19268129368150, 19268129368153),
  (19403256946440, 19403256946443), (19538664452137, 19538664452140), (19674351095386, 19674351095389), (19810316092388, 19810316092391),
  (19946558665325, 19946558665328), (20083078042287, 20083078042290), (20219873457195, 20219873457198), (20356944149732, 20356944149735),
  (20494289365274, 20494289365277), (20631908354817, 20631908354820), (20769800374914, 20769800374917), (20907964687601, 20907964687604),
  (21046400560338, 21046400560341), (21185107265941, 21185107265944), (21324084082517, 21324084082520), (21463330293404, 21463330293407),
  (21602845187110, 21602845187113), (21742628057249, 21742628057252), (21882678202483, 21882678202486), (22022994926464, 22022994926467),
  (22163577537775, 22163577537778), (22304425349876, 22304425349879), (22445537681044, 22445537681047), (22586913854320, 22586913854323),
  (22728553197456, 22728553197459), (22870455042860, 22870455042863), (23012618727545, 23012618727548), (23155043593073, 23155043593076),
  (23297728985512, 23297728985515), (23440674255380, 23440674255383), (23583878757595, 23583878757598), (23727341851432, 23727341851435),
  (23871062900469, 23871062900472), (24015041272545, 24015041272548), (24159276339711, 24159276339714), (24303767478183, 24303767478186),
  (24448514068301, 24448514068304), (24593515494482, 24593515494485), (24738771145176, 24738771145179), (24884280412823, 24884280412826),
  (25030042693815, 25030042693818), (25176057388446, 25176057388449), (25322323900880, 25322323900883), (25468841639102, 25468841639105),
  (25615610014885, 25615610014888), (25762628443746, 25762628443749), (25909896344911, 25909896344914), (26057413141271, 26057413141274),
  (26205178259351, 26205178259354), (26353191129268, 26353191129271), (26501451184698, 26501451184701), (26649957862836, 26649957862839),
  (26798710604362, 26798710604365)
]

def supportGridRelative539d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative539d160n128[i.val]!⟩

theorem supportGridValidRelative539d160n128 : supportGridRelative539d160n128.Valid (539/379:ℚ) (539/379:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0280_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_0_valid : cap_relativeHlawka330Band1Box0280_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_1_valid : cap_relativeHlawka330Band1Box0280_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_2_valid : cap_relativeHlawka330Band1Box0280_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_2) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_3_valid : cap_relativeHlawka330Band1Box0280_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_3) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_4_valid : cap_relativeHlawka330Band1Box0280_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_4) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_5_valid : cap_relativeHlawka330Band1Box0280_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_5) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_6_valid : cap_relativeHlawka330Band1Box0280_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0280_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0280_7_valid : cap_relativeHlawka330Band1Box0280_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0280_7) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0280 : ChartReplay 128 91 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n128 (by decide) (539/379:ℚ) 4023640019597416339152592941658739526054706990502922263999710090761297072762758735095763712912078061281118402239493106803701583823335922768763856381610004546777780101022186104386322610070702548797478787913377498152049624611667544534517928283380337809307193814075886443724885894802423458000683677860978552252728708127935428733757341622355253671573508677615365245950218189021236154459695085993863410766542066194858283752614993131053416228214746946847714592852326956414630641872794654952550188581411401829918791732872261116641680017428569141271272774296976799924563263072140470382463858285108642450955178361985331886105266306004407244662322945897757202231140908781682822322328283764155721557377285813540326251914358970634883827159167685048041379478687611518833354227883920783370217997583558549784667525928760825639975130769481341829600799699659882018315166383197511508521444123051330176069399022460372090686976967066446899429473568326434060066303792139055212251513401478898614537452444882780438119801066816875467466684854691340121684101641355808693980336426761129419234989879283257001614534573705821937691306113002797926546089032791848493943367270095634764020414473361077031041030992311199818605182645960638876368938263393459291142015089345443290802298235239550847754884340515418816416750334818865646489323645833860198688540136454267486287492530300758399688570974266886960804986736484710179780893858838479669496492383846055773308522393767064412011275641468698970370289589739702604018338229498426314218150336115186588149385024449668081284268666621551171649673207173818101795627988482594123537725898379482339004411605645490193400584455711600506841762417778507378455320728257497426497560169911934588703028222111566026003903197533985210693136060368461975197830622452474829779148569946986034244211721481310722712292117998264659229792618971492693266175499745111151598309615332520918401316286358159520026521744460112769569962279952618730434648714253609463458565816159487595644636488917545982405939339640506589644042398293344924149517413538735939066535291188497149790380880758057966483838574496719913923067214467263226272416358977408573714778317523510020266851732058064885516278899249369663129988509915633476756247800382209536657822944935656906108831259534529259569369031796102927551797397185722048217282059311700967601619233809079859054769875624761096240733595794575 j.val
  caps := ![cap_relativeHlawka330Band1Box0280_0,cap_relativeHlawka330Band1Box0280_1,cap_relativeHlawka330Band1Box0280_2,cap_relativeHlawka330Band1Box0280_3,cap_relativeHlawka330Band1Box0280_4,cap_relativeHlawka330Band1Box0280_5,cap_relativeHlawka330Band1Box0280_6,cap_relativeHlawka330Band1Box0280_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0280_0 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3759844513084072300344361038093383943874259248917687117177198667282057346218714826086882497526324027143733376287974346822995896680722346941300868476543124797915443987026749849293434685980186911617792275732884027843396511864642298632988966868562049 (-39023990371662148510391271/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_1 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3759871445611117282761025843322422623019838236180170314704633172660672621014343892335890365287405554272342916797573751744504439021823776817516738071106133157770381868038088218158311325571829509097256783410652622192646516036858722433771063722078337 (-2439016882855952993057571/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_2 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760097871585589835623796821235719484210543800528115529444429564141741521712316481737601374659479689116936159465579440250099722085169496785791299342169977864970621158199422769320268774258475472505668804661401230340836184924027089541519956372771072 (-2439163741861308240857571/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_3 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760023403408778914685648140848394573214144018953131108865865948019440952890400744626760342033869126998030944862820503761098787311407761450936529177639774535175006413878823785683665964801272709615855213579268227028626123345185744633185986615332993 (-19512923199013486325686257/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_4 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3759836959473972437835480820376353556634635805067395417015024949999702985406936379508458734383722858510880399409806657642838222478882515439260149419333935456299371329520212178686406089003746697117435025870403406658369685414134104457239563871740035 (-2438994549369575983120071/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_5 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3759953415304165349636976335157617830107949974096042621074810399063081144310784962613137157798134646093524134445458742096616638443282505450567595929842565786392373740396019729271105483409763298099350279306364608811170747333643647510299738759700611 (-19512560298106523823511257/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_6 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760308278697265207531009519574946861425817064482211357592432013964839456744572770854066567612525308071807817099234963644046211408587535760935689529523621606485137789502949498636315348537803498189704540296840008649422781751099023922414255421673732 (-195144018752490487203/45057500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_7 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760537700068845965699331753447650545675224881146006602008306561538895294077505651369702413175631546296045506989121778340190171733841749635152057700660500030865398099322047676876492480914254819406600938801752979481885880213342788947892548397322500 (-3903118483150579225626483/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_8 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3755365586951961567242066666327869012455101641584862558962435835139086175631962813973241331915039718641146834338032133391432303535202245997397221304659178491521056180808410137887839169776351155845319588053038745915005075106269013179081084688027909 (-7795500538650305296544493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_9 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760340394563654425848600925949199234310353301340339567983525161730759880047507659337292419483827023823443996057559085428860821525285680391388064311397015568492097079903253760872574133872822841671817253996114867813051473891614699460561980044124289 (-2439321081500335606948473/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_10 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3760179737090912675527912335541415834882460690069016464373182575554126068776808918010817205610600812333020938590010184587547482988855366928817429550646587587704301683293095866112863219293378572385178139127996957106408469667211676114965994544713991 (-1219608407356387072530087/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0280_11 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3752594844626580035635923722763661947547257119136499481808837994938700423963719845080682642987150473842926682010050154650182688477484115163807794343142642187130368592784113453182773844327177950810812593335048778778572473911976785106732462283051271 (-38948744857608817458329043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0280 : ChartTree 91 8 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0280_0)
            (.leaf leaf_relativeHlawka330Band1Box0280_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0280_2)
            (.leaf leaf_relativeHlawka330Band1Box0280_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0280_4)
            (.leaf leaf_relativeHlawka330Band1Box0280_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0280_6)
            (.leaf leaf_relativeHlawka330Band1Box0280_7))))
      (.leaf leaf_relativeHlawka330Band1Box0280_8))
    (.split 0 false
      (.leaf leaf_relativeHlawka330Band1Box0280_9)
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band1Box0280_10)
        (.leaf leaf_relativeHlawka330Band1Box0280_11)))

private def supportIndex_relativeHlawka330Band1Box0280 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0280_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0280.support (supportIndex_relativeHlawka330Band1Box0280 0 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0280_through91 : ∀ j : Fin 27, ((model_relativeHlawka330Band1Box0280.support (supportIndex_relativeHlawka330Band1Box0280 64 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0280 : ∀ j, ((model_relativeHlawka330Band1Box0280.support j).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0280 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0280_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0280 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0280_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0280_0_valid : leaf_relativeHlawka330Band1Box0280_0.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0280_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_1_valid : leaf_relativeHlawka330Band1Box0280_1.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0280_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_2_valid : leaf_relativeHlawka330Band1Box0280_2.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0280_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_3_valid : leaf_relativeHlawka330Band1Box0280_3.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0280_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_4_valid : leaf_relativeHlawka330Band1Box0280_4.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0280_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_5_valid : leaf_relativeHlawka330Band1Box0280_5.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0280_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_6_valid : leaf_relativeHlawka330Band1Box0280_6.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0280_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_7_valid : leaf_relativeHlawka330Band1Box0280_7.Valid model_relativeHlawka330Band1Box0280 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0280_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_8_valid : leaf_relativeHlawka330Band1Box0280_8.Valid model_relativeHlawka330Band1Box0280 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0280_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_9_valid : leaf_relativeHlawka330Band1Box0280_9.Valid model_relativeHlawka330Band1Box0280 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0280_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_10_valid : leaf_relativeHlawka330Band1Box0280_10.Valid model_relativeHlawka330Band1Box0280 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0280_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0280_11_valid : leaf_relativeHlawka330Band1Box0280_11.Valid model_relativeHlawka330Band1Box0280 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0280) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0280_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0280 : tree_relativeHlawka330Band1Box0280.Valid model_relativeHlawka330Band1Box0280 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0280_0_valid,leaf_relativeHlawka330Band1Box0280_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0280_2_valid,leaf_relativeHlawka330Band1Box0280_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0280_4_valid,leaf_relativeHlawka330Band1Box0280_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0280_6_valid,leaf_relativeHlawka330Band1Box0280_7_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0280_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0280_9_valid,⟨leaf_relativeHlawka330Band1Box0280_10_valid,leaf_relativeHlawka330Band1Box0280_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0280 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0280.orders model_relativeHlawka330Band1Box0280.signs := by
    simpa only [model_relativeHlawka330Band1Box0280,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0280.orders model_relativeHlawka330Band1Box0280.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0280.orders model_relativeHlawka330Band1Box0280.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0280.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0280_0_valid
    · exact cap_relativeHlawka330Band1Box0280_1_valid
    · exact cap_relativeHlawka330Band1Box0280_2_valid
    · exact cap_relativeHlawka330Band1Box0280_3_valid
    · exact cap_relativeHlawka330Band1Box0280_4_valid
    · exact cap_relativeHlawka330Band1Box0280_5_valid
    · exact cap_relativeHlawka330Band1Box0280_6_valid
    · exact cap_relativeHlawka330Band1Box0280_7_valid
  have hExtra : model_relativeHlawka330Band1Box0280.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0280.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0280,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0280.signs i (model_relativeHlawka330Band1Box0280.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0280 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n128,support_relativeHlawka330Band1Box0280,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0280 valid_relativeHlawka330Band1Box0280
private def model_relativeHlawka330Band1Box0281 : ChartReplay 128 95 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative539d160n128 (by decide) (539/379:ℚ) 67630963191724532869956958739900044636460752840993096369208775181888380019187463832113962693085321345086931137054472800667390255447945482121633787278583428901033495013479099295395953456217310696077718868872616352178659513491828663647315832973214630055431721349851038011848135541260240255042537594005930684424837540417670564973348612989602350112746475146847448778470886515991518775261386582590710520320665041575290217575259962132632722139882582849282166158987421771071579474460015416886724723921958411163148159899416030011381455373444268534772652493648602917706074392841392693106880694459528320082021960960246194616297079211232074995517985844211043171740332459281326836257055943567987993800968047653067792133222198426513875286018010064038094829983846355776940612963156940864033462212946453772447758502244142276819970440878775119117563091863972583291789774698315071612839028890040719619244767686027746290887701088531459868010760919292450647233470162423772451242351052326821003486069547883243246140230666079410027799157361608530052715260599916741347838097619059416995955752551812818972179175421982791113948325382879282961511335683745892820089785622229732844016844445701552852095980849039457344878242089785520060867877030121287599610070287008144335868880877017088398368505330097898215177970977627288981167755438940748744334101138134896050843467888294422603606834327730944673934499962105146755735645732456794030658423023629011096795973996043833873691306391110120938915513569208685669769562514848343394873468644295889644171737161527145174263117289422956870246733419399770133400460400681082144480925938340640488238634505534582011218380702474998960021417345386164181126936609321067232692910722371401482027551553243367750985762501039574587387124213604332138390751008980879621530363428985617573477248303747422305530306864289644289610802279917105517280197757471016291072678532182492031686604108687802331822765605873630232325092476377797919976351088883137677089598525476122511346607357940016952963901535566031598466221860047937997727358503940871807095481940062786963114022025810659348395304227968545789025845529053676286395008870197847783782950566072621832153331223855563176320258195431401925281368256287752926046720371888715538451152957630377657559845859468460222607927995118291975137350724023013292148246718555529607288191650130960869469758988876955195578642938936882892453147922076078332436354770670072545744217555426196795031048412174254250480412884844831263657626826 j.val
  caps := ![cap_relativeHlawka330Band1Box0280_1,cap_relativeHlawka330Band1Box0280_0,cap_relativeHlawka330Band1Box0280_2,cap_relativeHlawka330Band1Box0280_6,cap_relativeHlawka330Band1Box0280_3,cap_relativeHlawka330Band1Box0280_4,cap_relativeHlawka330Band1Box0280_7,cap_relativeHlawka330Band1Box0280_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0281_0 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759905254528046650555707509478382619497362260022356114096288405983304378010439611071196226436685934819798003596365563660134479824206884036907374174700486789269014344752247121636939944406585688129224531543489700341278245112762549080582115964637440 (-19512310244360689908459879/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_1 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759693727398322574566845457345026221772268456015200268950896096887897218177464871247012857347571976021009998614456650089380744666302503323123417682204654831174942890653626361484889954843642660108456646229068742940571113608830177494637760414703744 (-7804484936814903713715973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_2 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759862120809683882114366674704020142868901106096831872215375662523425512463534042213323040415991864071612955298003624785101193701917908340187961442999116572469454836411688142365092037609678049434829884419545416530225203768188372850488533087310080 (-39024173044053428232721513/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_3 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759676171766572680627378851513114018922390845070857998508724723736319506182022188916750367226270206393743688779720215142390745726298833471058154066047942092278954948322353625149277996659079637076149426564021930141861039936811151819965301057941632 (-19511121469125605000698473/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_4 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3745623826240974584200187073884269389213155881854939771661481654884016002162988728802802597985415701873738189647276484803194739453692309615491588791610334312131546311418413297375155031647147595097612397171799591099971076190450848611914414285910146 (-1214887232679484350361337/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_5 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759759027055288029571484948948323720499837011502915026566282750980354692410963637876908010014362851557723041069872579110396885071517325990753226517144929619239634939340190427524096972067720188843113474849994688298635800784026976770570368712069380 (-39023103633016263759908729/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_6 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759805078029964814964551179059481212324940828260028057419126807056267088010404654493539977158481965655370185517885530882097729409307328489931918823151999460228586558975873647865348309664728814760346863825186268497820633311378347016720267606380804 (-19511790314544191163736257/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_7 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3760382460357830601515268187115335363478101675849319465492718973969633186836997547922398714324617051414958445336926191520424939074796417475318995872318928675862624637733114057227596574273040721334692066282664790885378379956028984674684384760451332 (-304918547695272412872947/70402343750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_8 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3760534183733110427207221885281499135977647718698202016824891845834319515600244571516082772615132601139476499883523481639824557690309405547077660089560375766545724963956743670221270160437369990878959040934872571713912557999283324080657379180826884 (-7806229584073437048806993/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_9 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3757122478520368721808928040411788783709421311426248997517682965069805662905320972407090280755594242705942608532261620214638245514009177422038796237454862479698503582259711417846728051276963214214187904520904843122130915522970358842253848603570306 (-19497868870291852309034681/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_10 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3759688674293635050689828122119397361172532674455804996179207055200944347126761499884637634552361412769767706682205817065685117549470869587785637566624540438386280214913022785252029224983246572593385271947840695400337883295407750376643429807837447 (-39022372770504620779785249/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_11 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3760215968372459782697542167716717839892342130883862174987863893445200982198109192985643185322534494352864162908815761101308099516635714933856004952334162261960281261810426989166828401761699389909242148749916446775743840333470137406315793794617604 (-7805569062319043446404493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0281_12 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3755818595182495367060823962521129219930336877602518175565931594191101700990067085133521177029983062830240159886901565511185712874953209957183630841719637997931997687677234263880820874682507618726385992131698263363613626574637015766206614293352578 (-38982205364240306904479043/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0281 : ChartTree 95 8 :=
  .split 1 true
    (.split 2 false
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0281_0)
            (.leaf leaf_relativeHlawka330Band1Box0281_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0281_2)
            (.leaf leaf_relativeHlawka330Band1Box0281_3)))
        (.leaf leaf_relativeHlawka330Band1Box0281_4))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0281_5)
            (.leaf leaf_relativeHlawka330Band1Box0281_6))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0281_7)
            (.leaf leaf_relativeHlawka330Band1Box0281_8)))
        (.leaf leaf_relativeHlawka330Band1Box0281_9)))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0281_10)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0281_11)
        (.leaf leaf_relativeHlawka330Band1Box0281_12)))

private def supportIndex_relativeHlawka330Band1Box0281 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0281_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0281.support (supportIndex_relativeHlawka330Band1Box0281 0 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0281_through95 : ∀ j : Fin 31, ((model_relativeHlawka330Band1Box0281.support (supportIndex_relativeHlawka330Band1Box0281 64 (by decide) j)).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0281 : ∀ j, ((model_relativeHlawka330Band1Box0281.support j).witness).Valid supportGridRelative539d160n128 (539/379:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0281 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0281_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0281 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0281_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0281_0_valid : leaf_relativeHlawka330Band1Box0281_0.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0281_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_1_valid : leaf_relativeHlawka330Band1Box0281_1.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0281_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_2_valid : leaf_relativeHlawka330Band1Box0281_2.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0281_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_3_valid : leaf_relativeHlawka330Band1Box0281_3.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0281_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_4_valid : leaf_relativeHlawka330Band1Box0281_4.Valid model_relativeHlawka330Band1Box0281 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0281_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_5_valid : leaf_relativeHlawka330Band1Box0281_5.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0281_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_6_valid : leaf_relativeHlawka330Band1Box0281_6.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0281_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_7_valid : leaf_relativeHlawka330Band1Box0281_7.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0281_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_8_valid : leaf_relativeHlawka330Band1Box0281_8.Valid model_relativeHlawka330Band1Box0281 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0281_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_9_valid : leaf_relativeHlawka330Band1Box0281_9.Valid model_relativeHlawka330Band1Box0281 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0281_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_10_valid : leaf_relativeHlawka330Band1Box0281_10.Valid model_relativeHlawka330Band1Box0281 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0281_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_11_valid : leaf_relativeHlawka330Band1Box0281_11.Valid model_relativeHlawka330Band1Box0281 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0281_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0281_12_valid : leaf_relativeHlawka330Band1Box0281_12.Valid model_relativeHlawka330Band1Box0281 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0281) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0281_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0281 : tree_relativeHlawka330Band1Box0281.Valid model_relativeHlawka330Band1Box0281 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0281_0_valid,leaf_relativeHlawka330Band1Box0281_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0281_2_valid,leaf_relativeHlawka330Band1Box0281_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0281_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0281_5_valid,leaf_relativeHlawka330Band1Box0281_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0281_7_valid,leaf_relativeHlawka330Band1Box0281_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0281_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0281_10_valid,⟨leaf_relativeHlawka330Band1Box0281_11_valid,leaf_relativeHlawka330Band1Box0281_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0281 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(539/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0281.orders model_relativeHlawka330Band1Box0281.signs := by
    simpa only [model_relativeHlawka330Band1Box0281,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0281.orders model_relativeHlawka330Band1Box0281.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0281.orders model_relativeHlawka330Band1Box0281.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0281.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0280_1_valid
    · exact cap_relativeHlawka330Band1Box0280_0_valid
    · exact cap_relativeHlawka330Band1Box0280_2_valid
    · exact cap_relativeHlawka330Band1Box0280_6_valid
    · exact cap_relativeHlawka330Band1Box0280_3_valid
    · exact cap_relativeHlawka330Band1Box0280_4_valid
    · exact cap_relativeHlawka330Band1Box0280_7_valid
    · exact cap_relativeHlawka330Band1Box0280_5_valid
  have hExtra : model_relativeHlawka330Band1Box0281.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0281.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0281,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0281.signs i (model_relativeHlawka330Band1Box0281.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0281 p (269/80 : ℝ) (539/160:ℚ) (539/379:ℚ) supportGridRelative539d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative539d160n128,support_relativeHlawka330Band1Box0281,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0281 valid_relativeHlawka330Band1Box0281
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(539/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0280 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0281 p ha hb X h he ht

#print axioms solution
