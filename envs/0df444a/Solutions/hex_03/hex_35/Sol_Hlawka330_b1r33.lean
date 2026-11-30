-- Prove2me | solution 1 for Hlawka330.b1r33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:29:07.993537+00:00
-- url     : https://prove2.me/submissions/2f6705bc-5d31-454d-857c-bb77cb0ec622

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

def gridExponentsRelative27d8n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111202060639, 10111202060642), (10222767677772, 10222767677775), (10334695229665, 10334695229668),
  (10446983114162, 10446983114165), (10559629748302, 10559629748305), (10672633567948, 10672633567951), (10785993027425, 10785993027428),
  (10899706599161, 10899706599164), (11013772773350, 11013772773353), (11128190057612, 11128190057615), (11242956976671, 11242956976674),
  (11358072072033, 11358072072036), (11473533901679, 11473533901682), (11589341039764, 11589341039767), (11705492076319, 11705492076322),
  (11821985616969, 11821985616972), (11938820282648, 11938820282651), (12055994709334, 12055994709337), (12173507547772, 12173507547775),
  (12291357463227, 12291357463230), (12409543135219, 12409543135222), (12528063257285, 12528063257288), (12646916536731, 12646916536734),
  (12766101694402, 12766101694405), (12885617464448, 12885617464451), (13005462594100, 13005462594103), (13125635843453, 13125635843456),
  (13246135985249, 13246135985252), (13366961804670, 13366961804673), (13488112099129, 13488112099132), (13609585678077, 13609585678080),
  (13731381362802, 13731381362805), (13853497986239, 13853497986242), (13975934392784, 13975934392787), (14098689438111, 14098689438114),
  (14221761988995, 14221761988998), (14345150923133, 14345150923136), (14468855128978, 14468855128981), (14592873505568, 14592873505571),
  (14717204962364, 14717204962367), (14841848419090, 14841848419093), (14966802805575, 14966802805578), (15092067061600, 15092067061603),
  (15217640136749, 15217640136752), (15343520990260, 15343520990263), (15469708590881, 15469708590884), (15596201916730, 15596201916733),
  (15722999955157, 15722999955160), (15850101702607, 15850101702610), (15977506164489, 15977506164492), (16105212355044, 16105212355047),
  (16233219297218, 16233219297221), (16361526022541, 16361526022544), (16490131570998, 16490131571001), (16619034990914, 16619034990917),
  (16748235338835, 16748235338838), (16877731679411, 16877731679414), (17007523085287, 17007523085290), (17137608636986, 17137608636989),
  (17267987422805, 17267987422808), (17398658538707, 17398658538710), (17529621088217, 17529621088220), (17660874182317, 17660874182320),
  (17792416939346, 17792416939349), (17924248484902, 17924248484905), (18056367951745, 18056367951748), (18188774479702, 18188774479705),
  (18321467215570, 18321467215573), (18454445313029, 18454445313032), (18587707932549, 18587707932552), (18721254241302, 18721254241305),
  (18855083413074, 18855083413077), (18989194628182, 18989194628185), (19123587073388, 19123587073391), (19258259941819, 19258259941822),
  (19393212432883, 19393212432886), (19528443752191, 19528443752194), (19663953111480, 19663953111483), (19799739728534, 19799739728537),
  (19935802827110, 19935802827113), (20072141636864, 20072141636867), (20208755393277, 20208755393280), (20345643337586, 20345643337589),
  (20482804716708, 20482804716711), (20620238783178, 20620238783181), (20757944795076, 20757944795079), (20895922015962, 20895922015965),
  (21034169714808, 21034169714811), (21172687165938, 21172687165941), (21311473648960, 21311473648963), (21450528448704, 21450528448707),
  (21589850855161, 21589850855164), (21729440163425, 21729440163428), (21869295673630, 21869295673633), (22009416690890, 22009416690893),
  (22149802525249, 22149802525252), (22290452491613, 22290452491616), (22431365909706, 22431365909709), (22572542104005, 22572542104008),
  (22713980403692, 22713980403695), (22855680142598, 22855680142601), (22997640659153, 22997640659156), (23139861296332, 23139861296335),
  (23282341401604, 23282341401607), (23425080326885, 23425080326888), (23568077428485, 23568077428488), (23711332067064, 23711332067067),
  (23854843607577, 23854843607580), (23998611419237, 23998611419240), (24142634875459, 24142634875462), (24286913353822, 24286913353825),
  (24431446236017, 24431446236020), (24576232907809, 24576232907812), (24721272758990, 24721272758993), (24866565183338, 24866565183341),
  (25012109578571, 25012109578574), (25157905346310, 25157905346313), (25303951892036, 25303951892039), (25450248625047, 25450248625050),
  (25596794958422, 25596794958425), (25743590308980, 25743590308983), (25890634097239, 25890634097242), (26037925747384, 26037925747387),
  (26185464687222, 26185464687225), (26333250348149, 26333250348152), (26481282165114, 26481282165117), (26629559576579, 26629559576582),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative27d8n128[i.val]!⟩

theorem supportGridValidRelative27d8n128 : supportGridRelative27d8n128.Valid (27/19:ℚ) (27/19:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0330_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(218599/100000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_0_valid : cap_relativeHlawka330Band1Box0330_0.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_0) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(109229/50000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_1_valid : cap_relativeHlawka330Band1Box0330_1.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_1) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995488916579/2000000000000:ℚ),(252879/12500000:ℚ),(109229/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_2_valid : cap_relativeHlawka330Band1Box0330_2.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_2) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(218599/100000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_3_valid : cap_relativeHlawka330Band1Box0330_3.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_3) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(218599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_4_valid : cap_relativeHlawka330Band1Box0330_4.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_4) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(224019/20000000:ℚ),(252879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_5_valid : cap_relativeHlawka330Band1Box0330_5.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_5) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000477/625000000000:ℚ),(224163/20000000:ℚ),(224163/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_6_valid : cap_relativeHlawka330Band1Box0330_6.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_6) (p:=(269/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954919882563/10000000000000:ℚ),(2021733/100000000:ℚ),(2021733/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_7_valid : cap_relativeHlawka330Band1Box0330_7.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_7) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(4595469871/5000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0330_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977444595063/10000000000000:ℚ),(252879/12500000:ℚ),(224019/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0330_8_valid : cap_relativeHlawka330Band1Box0330_8.Valid (269/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0330_8) (p:=(269/80:ℚ)) (caps:=![⟨(4595469871/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4595469871/5000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94530788221/10000000000000:ℚ),(94530788221/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0330 : ChartReplay 128 90 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n128 (by decide) (27/19:ℚ) 23321183097800314476285171380306191959688234153141690208924907648596497741530474397166890295037260513740115982308270991010575759361029211693747131676475169734938212836276696638487450788198999931073679611700702265923461051574418201967400059738426278743991230347488418940524298348623669052309211938779230943337130677012662501599500971394661420639056381641716559512139880841058369733911847249418762246530512073729368497163436697452314179141624364888549394908534746455643274776581384488951410390511536210357265659692926700875351839992633755770821414028989669343496177673448294287106039494450690060210254087292568743972830861922093432885753367440666013541010482513838200320989934826355911074744810395388832824395655674273461167303114164382564146468232698399390151174343359112856936549000006957394562969909691051598224675314523660854136968139003354912218500572867050007138810292618860513259462436260847998470417976815089901260398500817877204854180856934740769947449223749034241332536105231618630915851354524822886895151042533953916050847094541760054326177670862155855362799925594041533101293776123484761306985284729441652574697301411474503350281687435798290146967756792112807153891331025288983432109180728965624921757013873221422331800694738135230175571850005908670215499277817228986268581071509856627351039849300060579420469828717613325802748456276526379359403610513054845658570939922339837502004576751000300027363429079398922203044673605362685032631072407973777932171235286376410154998101433569739648048760908414869329597587408610501978529463468496875771214956827891100389312355701274969301045486870720541680769991391705928204057763484191591500387951199467970516945853480626364040672590418904118158933038535763746358318539233092988802285427237820049790149571427461194657591416602696809277482682216062970529817006599648702626078302128215213781344987763600948026557468692017419286460723210552199060306640042689667273367747367451932362425216167615258305040816676401985212589009584658215228392425199466361592970070530167812189972860212575537642490256699458384854380734192100541023329187010242631794519413427753601365814699702926342693002876903353065921746256280553626226160199508265668515831380041284154024168363723278230685880231970542104700604970431401189616911510738111298562635650038459629448583269282627532862193189713641434272622169 j.val
  caps := ![cap_relativeHlawka330Band1Box0330_0,cap_relativeHlawka330Band1Box0330_1,cap_relativeHlawka330Band1Box0330_2,cap_relativeHlawka330Band1Box0330_3,cap_relativeHlawka330Band1Box0330_4,cap_relativeHlawka330Band1Box0330_5,cap_relativeHlawka330Band1Box0330_6,cap_relativeHlawka330Band1Box0330_7,cap_relativeHlawka330Band1Box0330_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0330_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759103660214874764925643926590786810091616802509840331567183824797151996445122045952942412527577019310841714962217589920983054593271242647335473539700828718467216656929998866493562041369422145679607898277725149384755703052064002751433068564074752 (-19508150994553159565603487/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759103399745561616642296698701998403110368294575913295076435052127455014986587479736206753817306525138947384003787137814265354155606530310798602989810870559653985098884997654380044015016357037000610974683045952170791336045890461163026661685743872 (-39016298151448085680486839/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3760503682776465878303807551533874240038879687270397348766898725327510772736938322076193553028069096326510105646752351395114955324213247318636459519897438993469378705769155137937211588067096595307344340469001792080545701736275328856903818330116224 (-39030832104180860062242649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759587429871366951422966354062744288922293328753207507504431943581694238204059479145019649893494063051444405089778049630195304006041784591260532460082153356653675930289256224050395334905208905853857842450641419722201828036338224250680717728960772 (-39021321923891401745492649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759899550250074755639377289043510504910201004126335740635894411507039618109205810839342089198054054965678955562058055759552506747222740302221045474970361433986916836893197496644858926565069360175692620734430655328392988467440107901500891628720384 (-4878070168149962739236021/1126437500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759416431766867043097327173242166882999122282783279214326408578225318528417463839313575287318506772507659863475193854558145307450386997489639474687211777326752553278636450733329989202853433930519322111272484555140564273791760027763907316033147138 (-19509773979936607211188381/4505750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3745111170537584982805114113348346461774968249827645819052179283124288604807535663623022825676185851391902918871519324792889497864122963849725235432113292753555432863638393020190425877743532111085054464274844202349371759064149363658294635990589570 (-1214720967054036938238299/281609375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759105014655306660096934385937698722118542995638290567239577155135062005223656015268651302956476922810390303763028597651421367902344153533317976960565613194059522228069093526639845225985402846464540279812455382875742491181279248481427133823340800 (-39016314246986696230636839/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3758708840829040906677647470857443441738769435363827216866483862219123728365799452965059406464688110736334139211333333167508925701040294121597424584889100614101886701262786387271400624123317568360538854433085857198481449292536828614612535540281472 (-7802440609855517563975973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3757610129169635634266130631659968577289383120348170202207166043688915972564881947764769770500055706541886848067354773431687969596432918583626380185162971889643735899335507758839524110145109292052140240281184863145018584710658558446496515868741892 (-7800159834631166084205973/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759700734022862688955504676436436315206489122985176004672813945674749878699272752414039831526347095251598652956808470605104723745556772760632289284726397946641925178198013216377962592962755942869069948429499902886131866826033547602846794224390400 (-7804499786386882056645831/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759383560539467647758731215411543628388886300627353832901827832235440125295853457534872384399650684766510260228520249697092108823230268453355988509798088646203686354540745058519580484968516908449114904230404723798561206527014702787203158006714626 (-2438700355925476680122397/563218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759558648012193992453024652748507055283656753673211959902598641909812227461524726410102571505926981609092060530116106459148917265987225023326717130654119728429027376833892258172031129126492273032684571162574921767169245942158041402934403883487492 (-39021023267779413400892649/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_13 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759497281441865600708363517042684312341773557957381902034352766593541219507518376197583548790783820602495284652842869787323025259850370938108787365820847016061302887160898411583938902802713549749996909414731577723058333665897057325926864715665668 (-3902038582440042063220233/901150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_14 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759857223986584297093509407663583422293721981433556081658002346602200373002768563886206357708668713724232572502042129649291860421216363343246766367242663416005418361317807143086448825507317642953442865246803161196266854888606489576187875352269056 (-39024122827322392836972181/9011500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_15 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759588393607828060873187568036760998450546884986350884762640691166590682651238004785270101247084418191027466320954644016428343829411317814215359090512424169501677515940670994739068676877899951213144684618806540564658172260538693794345639999852802 (-7804266470522722479794027/1802300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0330_16 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3759309378878901664785973027270088982208673729043449655195233232159509310547365964498662079145975754739223437623165798203404990853322452650758988176660013332843646917920956707958924378917671094906479273206658515731963397210281148578519777941176450 (-19509217871721652580666073/4505750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0330 : ChartTree 90 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0330_0)
              (.leaf leaf_relativeHlawka330Band1Box0330_1))
            (.leaf leaf_relativeHlawka330Band1Box0330_2))
          (.leaf leaf_relativeHlawka330Band1Box0330_3))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0330_4)
          (.leaf leaf_relativeHlawka330Band1Box0330_5)))
      (.leaf leaf_relativeHlawka330Band1Box0330_6))
    (.split 0 true
      (.split 1 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0330_7)
              (.leaf leaf_relativeHlawka330Band1Box0330_8))
            (.leaf leaf_relativeHlawka330Band1Box0330_9))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0330_10)
              (.leaf leaf_relativeHlawka330Band1Box0330_11))
            (.leaf leaf_relativeHlawka330Band1Box0330_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0330_13)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0330_14)
            (.leaf leaf_relativeHlawka330Band1Box0330_15))))
      (.leaf leaf_relativeHlawka330Band1Box0330_16))

private def supportIndex_relativeHlawka330Band1Box0330 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0330_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0330.support (supportIndex_relativeHlawka330Band1Box0330 0 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0330_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band1Box0330.support (supportIndex_relativeHlawka330Band1Box0330 64 (by decide) j)).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0330 : ∀ j, ((model_relativeHlawka330Band1Box0330.support j).witness).Valid supportGridRelative27d8n128 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0330 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0330_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0330 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0330_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0330_0_valid : leaf_relativeHlawka330Band1Box0330_0.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0330_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_1_valid : leaf_relativeHlawka330Band1Box0330_1.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0330_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_2_valid : leaf_relativeHlawka330Band1Box0330_2.Valid model_relativeHlawka330Band1Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0330_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_3_valid : leaf_relativeHlawka330Band1Box0330_3.Valid model_relativeHlawka330Band1Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0330_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_4_valid : leaf_relativeHlawka330Band1Box0330_4.Valid model_relativeHlawka330Band1Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0330_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_5_valid : leaf_relativeHlawka330Band1Box0330_5.Valid model_relativeHlawka330Band1Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0330_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_6_valid : leaf_relativeHlawka330Band1Box0330_6.Valid model_relativeHlawka330Band1Box0330 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0330_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_7_valid : leaf_relativeHlawka330Band1Box0330_7.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0330_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_8_valid : leaf_relativeHlawka330Band1Box0330_8.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0330_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_9_valid : leaf_relativeHlawka330Band1Box0330_9.Valid model_relativeHlawka330Band1Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0330_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_10_valid : leaf_relativeHlawka330Band1Box0330_10.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0330_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_11_valid : leaf_relativeHlawka330Band1Box0330_11.Valid model_relativeHlawka330Band1Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0330_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_12_valid : leaf_relativeHlawka330Band1Box0330_12.Valid model_relativeHlawka330Band1Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0330_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_13_valid : leaf_relativeHlawka330Band1Box0330_13.Valid model_relativeHlawka330Band1Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0330_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_14_valid : leaf_relativeHlawka330Band1Box0330_14.Valid model_relativeHlawka330Band1Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0330_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_15_valid : leaf_relativeHlawka330Band1Box0330_15.Valid model_relativeHlawka330Band1Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0330_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0330_16_valid : leaf_relativeHlawka330Band1Box0330_16.Valid model_relativeHlawka330Band1Box0330 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0330_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0330 : tree_relativeHlawka330Band1Box0330.Valid model_relativeHlawka330Band1Box0330 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0330_0_valid,leaf_relativeHlawka330Band1Box0330_1_valid⟩,leaf_relativeHlawka330Band1Box0330_2_valid⟩,leaf_relativeHlawka330Band1Box0330_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0330_4_valid,leaf_relativeHlawka330Band1Box0330_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0330_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0330_7_valid,leaf_relativeHlawka330Band1Box0330_8_valid⟩,leaf_relativeHlawka330Band1Box0330_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0330_10_valid,leaf_relativeHlawka330Band1Box0330_11_valid⟩,leaf_relativeHlawka330Band1Box0330_12_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0330_13_valid,⟨leaf_relativeHlawka330Band1Box0330_14_valid,leaf_relativeHlawka330Band1Box0330_15_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0330_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0330 (p : ℝ) (hpa : (269/80 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0330.orders model_relativeHlawka330Band1Box0330.signs := by
    simpa only [model_relativeHlawka330Band1Box0330,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0330.orders model_relativeHlawka330Band1Box0330.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0330.orders model_relativeHlawka330Band1Box0330.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0330.caps j).Valid (269/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0330_0_valid
    · exact cap_relativeHlawka330Band1Box0330_1_valid
    · exact cap_relativeHlawka330Band1Box0330_2_valid
    · exact cap_relativeHlawka330Band1Box0330_3_valid
    · exact cap_relativeHlawka330Band1Box0330_4_valid
    · exact cap_relativeHlawka330Band1Box0330_5_valid
    · exact cap_relativeHlawka330Band1Box0330_6_valid
    · exact cap_relativeHlawka330Band1Box0330_7_valid
    · exact cap_relativeHlawka330Band1Box0330_8_valid
  have hExtra : model_relativeHlawka330Band1Box0330.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0330.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0330,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0330.signs i (model_relativeHlawka330Band1Box0330.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0330 p (269/80 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n128,support_relativeHlawka330Band1Box0330,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0330 valid_relativeHlawka330Band1Box0330
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (269/80 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (137637007/112643750 : ℝ) (4906074279/2252875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0330 p ha hb X h he ht

#print axioms solution
