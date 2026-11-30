-- Prove2me | solution 1 for Hlawka330.b1r24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:14:38.981443+00:00
-- url     : https://prove2.me/submissions/08dc359e-fc69-47e9-98c1-fbd3e3a7ebe4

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

def gridExponentsRelative1077d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223032152912, 10223032152915), (10447519546203, 10447519546206), (10673449409559, 10673449409562),
  (10900809274288, 10900809274291), (11129586961847, 11129586961850), (11359770572971, 11359770572974), (11591348477357, 11591348477360),
  (11824309303868, 11824309303871), (12058641931231, 12058641931234), (12294335479188, 12294335479191), (12531379300074, 12531379300077),
  (12769762970803, 12769762970806), (13009476285231, 13009476285234), (13250509246870, 13250509246873), (13492852061944, 13492852061947),
  (13736495132756, 13736495132759), (13981429051355, 13981429051358), (14227644593480, 14227644593483), (14475132712772, 14475132712775),
  (14723884535236, 14723884535239), (14973891353938, 14973891353941), (15225144623926, 15225144623929), (15477635957364, 15477635957367),
  (15731357118865, 15731357118868), (15986300021016, 15986300021019), (16242456720080, 16242456720083), (16499819411877, 16499819411880),
  (16758380427814, 16758380427817), (17018132231084, 17018132231087), (17279067413004, 17279067413007), (17541178689492, 17541178689495),
  (17804458897679, 17804458897682), (18068900992650, 18068900992653), (18334498044299, 18334498044302), (18601243234309, 18601243234312),
  (18869129853226, 18869129853229), (19138151297657, 19138151297660), (19408301067552, 19408301067555), (19679572763587, 19679572763590),
  (19951960084641, 19951960084644), (20225456825356, 20225456825359), (20500056873781, 20500056873784), (20775754209097, 20775754209100),
  (21052542899418, 21052542899421), (21330417099662, 21330417099665), (21609371049497, 21609371049500), (21889399071350, 21889399071353),
  (22170495568483, 22170495568486), (22452655023127, 22452655023130), (22735871994680, 22735871994683), (23020141117957, 23020141117960),
  (23305457101497, 23305457101500), (23591814725924, 23591814725927), (23879208842354, 23879208842357), (24167634370851, 24167634370854),
  (24457086298936, 24457086298939), (24747559680130, 24747559680133), (25039049632551, 25039049632554), (25331551337542, 25331551337545),
  (25625060038347, 25625060038350), (25919571038822, 25919571038825), (26215079702181, 26215079702184), (26511581449781, 26511581449784),
  (26809071759942, 26809071759945)
]

def supportGridRelative1077d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1077d320n64[i.val]!⟩

theorem supportGridValidRelative1077d320n64 : supportGridRelative1077d320n64.Valid (1077/757:ℚ) (1077/757:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0240_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_0_valid : cap_relativeHlawka330Band1Box0240_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063/2500000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_1_valid : cap_relativeHlawka330Band1Box0240_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999559802177/2000000000000:ℚ),(197339/50000000:ℚ),(43717/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_2_valid : cap_relativeHlawka330Band1Box0240_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_2) (p:=(269/80:ℚ)) (caps:=![⟨(893606993/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(893606993/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_3_valid : cap_relativeHlawka330Band1Box0240_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_3) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_4_valid : cap_relativeHlawka330Band1Box0240_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_4) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_5_valid : cap_relativeHlawka330Band1Box0240_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_5) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_6_valid : cap_relativeHlawka330Band1Box0240_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_6) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_7_valid : cap_relativeHlawka330Band1Box0240_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_7) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0240_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0240_8_valid : cap_relativeHlawka330Band1Box0240_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0240_8) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0240 : ChartReplay 64 105 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1077d320n64 (by decide) (1077/757:ℚ) 1102940204828495718208625488835660920263783523767139043760327838261758689695445624998876200713773697302164247852060727418273989243823169446169986914889011662216575305578099317737677579362208964269265842920489755690233150794390847746191652597846077306708059126274761256562649305455973294246938261752146312508214719352271512697205524451742025924663894944061690404426551580672852629550043670283584739520554418151974054238352510246136069485219960081679178474478424588240822754559673469041430537748230846202211366698641863239972628578606310034672812809378734452664910660451526973460650244331413922332419160595168025428907965048037640608893532729093545789258656352178858231258312230375158989663812195570783829467031677899232636313319339830999967418470277514707199359906086852823328708994042145346455889791333810632334911775427227420558821427245069702576052607648791084587018553657776086459812442329301898179016989746708599204897699734580377939530991044297955242132970244870072593478409848869185800808410529124024098819944569404724304966158560379351321307346206940282736996460036275363289514105913615926289040924319255413442888914459376008743558883092857139547707002160824732336467678550923947317111383517343987120767919541028065654246117963339985026996650566568220847709537010935631686271846840498790968522587904364022895138268971910520537416813743180231356405075469034791938153544651496557051119558427363316783824813364408009147820219353375397395061187198463088482713892600498382483646892239837643329442196341240012496411313163017730276714937560325559779764666471578676475179546134394782788833762392803729701497998660173997435422856108224364280998799694820294207279614757249160306236626964587872869976940499971296796121253008396147190092149727093090922751326632894045062281659989244338446267843163401928191821612546378446450117225926639165899096564378429944478199116811826733677869319654872039323175717087542729716875764814322289713206326600547895954757889810040691243998715009465901736994372174754369400309673928260074556419955675780748648859287966222804581169553738449714266599354890756153884873586855205438135862047433013661927953463815576305628623423482402890843461887015868721855143127412275424453999248897485074360507131330305209456743454644320741896381753271094384638478958505155787376691983100428010471968560317361227394320144498424887903881639735001206377955173531177311894882885721869142875747121916413555856212470363086305293054135598392038552106787855477253600397419645565933929554448846379179036285762059320681168386855900166861813293840531439257454769823420434383647534914975435064600891447527042510419454727311717765685965866380219867234283382013467146976530415951101698361758840336668907069466372906114795890 j.val
  caps := ![cap_relativeHlawka330Band1Box0240_0,cap_relativeHlawka330Band1Box0240_1,cap_relativeHlawka330Band1Box0240_2,cap_relativeHlawka330Band1Box0240_3,cap_relativeHlawka330Band1Box0240_4,cap_relativeHlawka330Band1Box0240_5,cap_relativeHlawka330Band1Box0240_6,cap_relativeHlawka330Band1Box0240_7,cap_relativeHlawka330Band1Box0240_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0240_0 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759636892994054594803581351703348863657903954902675152293937759359511527352406270465980363194088774401563985528700988644260110697789606589412755946579786396146051612959065055770250601827451001733553870140957281142621780590108321126539084689723648 (-39021834872692433361985461/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_1 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759619155033785712872521575147639657531678303809888146755859544432401797418882058134466050789808617713841361389309162639773956722651998425311215917213146550620489874541032495260299332126256328616301381439549224824479092215990260436076586206646528 (-19510825511212961867903487/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_2 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759896606946828864927181885220455486656599213215031900115555038085223412644336545491719016372933051178450874318228212082515185133457952794767640966967741655551911036365812086725586368344368498172544912301083182733913641446696464993862848451985537 (-39024531808276697664540477/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_3 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760502172054445904844616435232937785788165033601673841729927313424154624933780914948864493790069883189579563325992186342466946499532406347183719988162976749551451225068185805990041364802646986135273702183369992619845015103735553489551183428604162 (-7806163184951692422888597/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_4 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760322500321797240505281294763655347914617449675273838835775257820329426939015403750805474365604048295166576995876341302129749275221381775997078628907197184795622596453370304021745685925164115327422916219209568173168647069423800257225934269468928 (-1219654720989712197506511/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_5 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760227819726237039952073012426167985525093452941318649207976663693975711015058051277353246138529534692687564896178198856893954551834694074946918377609202391932266891662901769423420738934744840595364141886855806022134631420042655041507660170416384 (-2439248019043169542809897/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_6 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759998606730106870559283142531195038932923557374924989061583277868359429838719259510392141574347383341438339465742859628136630841002071184156476717221840301044842537268343144015900455662091918320277561133369181759851949353396740804200897129632000 (-609774838653816404920443/140804687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_7 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760358106476992020486384627836879021560005210611664360353032155706578991425564171201560145922010337303319720884444014189571370510992346333947989306603908440703478126948722551119677588196280209654555529261853499158036148842359184490003770482499714 (-39029320864533609064805433/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_8 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760241390177485497456511027764367741896277846358645404963003272639774039906798719613381570890479054169737418873263943966422646236200961249317600229788953963569893646097724407587852776341915940624314108843966253714007632751810808334797260778332288 (-7805622151813810175453331/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_9 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759820315484821049107664688586534566715619913692282673021326561301890715909909391819539177397114115539777128977306643158079809829013090879400443352272864679927916507520567687316112627501985208166712400692040249483793452077054290448962146586902656 (-19511869601106031496119773/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_10 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759583470737797394577296980644066689000271757590326215816384916774244904087953933072737474418613260255403067859426169813255458102970049483265611483120769611030627885524083294539674389252870403109376637538147162326792782126957099343273876569579648 (-39021281735479449817668033/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_11 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759489154799276118631909599610843818565052344735074062541717329146982879773879998802594642814879614574736011982862741708944211529219874537662575382974092349877842862053941534953651194979587403542116491083611995466382449275521771189948031789486208 (-7804060369556533050065973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_12 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3760519831873920771003478744303452316888365315227575499602347619584103661928321932658611707352673501762511845326888852214516514035544730658451834306905973129284264727458361359638589479007478779751042511623178736173346018711136006359856417759187207 (-7806199930068655224344493/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0240_13 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3759637101369505667161400274272128032139148290196928364006575110331595491690209416921246481855665264455191178432448448615588877548906966894991714175350421098418829718072570767406596445833541070950537296401332545870015122129355982123155619972534535 (-39021837392087888220396897/9011500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0240 : ChartTree 105 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0240_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0240_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0240_2)
                    (.leaf leaf_relativeHlawka330Band1Box0240_3))))
              (.leaf leaf_relativeHlawka330Band1Box0240_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0240_5)
              (.leaf leaf_relativeHlawka330Band1Box0240_6)))
          (.leaf leaf_relativeHlawka330Band1Box0240_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0240_8)
            (.leaf leaf_relativeHlawka330Band1Box0240_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0240_10)
            (.leaf leaf_relativeHlawka330Band1Box0240_11))))
      (.leaf leaf_relativeHlawka330Band1Box0240_12))
    (.leaf leaf_relativeHlawka330Band1Box0240_13)

private def supportIndex_relativeHlawka330Band1Box0240 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0240_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0240.support (supportIndex_relativeHlawka330Band1Box0240 0 (by decide) j)).witness).Valid supportGridRelative1077d320n64 (1077/757:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0240_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band1Box0240.support (supportIndex_relativeHlawka330Band1Box0240 64 (by decide) j)).witness).Valid supportGridRelative1077d320n64 (1077/757:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0240 : ∀ j, ((model_relativeHlawka330Band1Box0240.support j).witness).Valid supportGridRelative1077d320n64 (1077/757:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0240 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0240_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0240 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0240_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0240_0_valid : leaf_relativeHlawka330Band1Box0240_0.Valid model_relativeHlawka330Band1Box0240 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0240_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_1_valid : leaf_relativeHlawka330Band1Box0240_1.Valid model_relativeHlawka330Band1Box0240 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0240_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_2_valid : leaf_relativeHlawka330Band1Box0240_2.Valid model_relativeHlawka330Band1Box0240 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0240_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_3_valid : leaf_relativeHlawka330Band1Box0240_3.Valid model_relativeHlawka330Band1Box0240 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0240_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_4_valid : leaf_relativeHlawka330Band1Box0240_4.Valid model_relativeHlawka330Band1Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0240_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_5_valid : leaf_relativeHlawka330Band1Box0240_5.Valid model_relativeHlawka330Band1Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0240_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_6_valid : leaf_relativeHlawka330Band1Box0240_6.Valid model_relativeHlawka330Band1Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0240_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_7_valid : leaf_relativeHlawka330Band1Box0240_7.Valid model_relativeHlawka330Band1Box0240 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0240_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_8_valid : leaf_relativeHlawka330Band1Box0240_8.Valid model_relativeHlawka330Band1Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0240_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_9_valid : leaf_relativeHlawka330Band1Box0240_9.Valid model_relativeHlawka330Band1Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0240_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_10_valid : leaf_relativeHlawka330Band1Box0240_10.Valid model_relativeHlawka330Band1Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0240_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_11_valid : leaf_relativeHlawka330Band1Box0240_11.Valid model_relativeHlawka330Band1Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0240_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_12_valid : leaf_relativeHlawka330Band1Box0240_12.Valid model_relativeHlawka330Band1Box0240 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0240_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0240_13_valid : leaf_relativeHlawka330Band1Box0240_13.Valid model_relativeHlawka330Band1Box0240 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0240) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0240_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0240 : tree_relativeHlawka330Band1Box0240.Valid model_relativeHlawka330Band1Box0240 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0240_0_valid,⟨leaf_relativeHlawka330Band1Box0240_1_valid,⟨leaf_relativeHlawka330Band1Box0240_2_valid,leaf_relativeHlawka330Band1Box0240_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0240_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0240_5_valid,leaf_relativeHlawka330Band1Box0240_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0240_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0240_8_valid,leaf_relativeHlawka330Band1Box0240_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0240_10_valid,leaf_relativeHlawka330Band1Box0240_11_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0240_12_valid⟩,leaf_relativeHlawka330Band1Box0240_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0240 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(1077/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0240.orders model_relativeHlawka330Band1Box0240.signs := by
    simpa only [model_relativeHlawka330Band1Box0240,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0240.orders model_relativeHlawka330Band1Box0240.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0240.orders model_relativeHlawka330Band1Box0240.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0240.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0240_0_valid
    · exact cap_relativeHlawka330Band1Box0240_1_valid
    · exact cap_relativeHlawka330Band1Box0240_2_valid
    · exact cap_relativeHlawka330Band1Box0240_3_valid
    · exact cap_relativeHlawka330Band1Box0240_4_valid
    · exact cap_relativeHlawka330Band1Box0240_5_valid
    · exact cap_relativeHlawka330Band1Box0240_6_valid
    · exact cap_relativeHlawka330Band1Box0240_7_valid
    · exact cap_relativeHlawka330Band1Box0240_8_valid
  have hExtra : model_relativeHlawka330Band1Box0240.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0240.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0240,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0240.signs i (model_relativeHlawka330Band1Box0240.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0240 p (269/80 : ℝ) (1077/320:ℚ) (1077/757:ℚ) supportGridRelative1077d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1077d320n64,support_relativeHlawka330Band1Box0240,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0240 valid_relativeHlawka330Band1Box0240
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(1077/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0240 p ha hb X h he ht

#print axioms solution
