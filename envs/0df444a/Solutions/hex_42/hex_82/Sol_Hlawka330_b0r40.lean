-- Prove2me | solution 1 for Hlawka330.b0r40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:13:05.700386+00:00
-- url     : https://prove2.me/submissions/4ecc5edc-d743-4623-986e-0f45167a7188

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

def gridExponentsRelative531d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112005816402, 10112005816405), (10224386715058, 10224386715061), (10337141052272, 10337141052275),
  (10450267204068, 10450267204071), (10563763565799, 10563763565802), (10677628551779, 10677628551782), (10791860594915, 10791860594918),
  (10906458146352, 10906458146355), (11021419675133, 11021419675136), (11136743667857, 11136743667860), (11252428628355, 11252428628358),
  (11368473077369, 11368473077372), (11484875552245, 11484875552248), (11601634606625, 11601634606628), (11718748810156, 11718748810159),
  (11836216748199, 11836216748202), (11954037021550, 11954037021553), (12072208246166, 12072208246169), (12190729052898, 12190729052901),
  (12309598087229, 12309598087232), (12428814009020, 12428814009023), (12548375492264, 12548375492267), (12668281224841, 12668281224844),
  (12788529908283, 12788529908286), (12909120257540, 12909120257543), (13030051000761, 13030051000764), (13151320879065, 13151320879068),
  (13272928646332, 13272928646335), (13394873068991, 13394873068994), (13517152925813, 13517152925816), (13639767007712, 13639767007715),
  (13762714117546, 13762714117549), (13885993069928, 13885993069931), (14009602691036, 14009602691039), (14133541818430, 14133541818433),
  (14257809300874, 14257809300877), (14382403998157, 14382403998160), (14507324780924, 14507324780927), (14632570530506, 14632570530509),
  (14758140138757, 14758140138760), (14884032507890, 14884032507893), (15010246550325, 15010246550328), (15136781188528, 15136781188531),
  (15263635354862, 15263635354865), (15390807991444, 15390807991447), (15518298049991, 15518298049994), (15646104491687, 15646104491690),
  (15774226287037, 15774226287040), (15902662415735, 15902662415738), (16031411866528, 16031411866531), (16160473637088, 16160473637091),
  (16289846733879, 16289846733882), (16419530172038, 16419530172041), (16549522975245, 16549522975248), (16679824175607, 16679824175610),
  (16810432813539, 16810432813542), (16941347937644, 16941347937647), (17072568604605, 17072568604608), (17204093879069, 17204093879072),
  (17335922833538, 17335922833541), (17468054548264, 17468054548267), (17600488111140, 17600488111143), (17733222617601, 17733222617604),
  (17866257170518, 17866257170521), (17999590880100, 17999590880103), (18133222863799, 18133222863802), (18267152246208, 18267152246211),
  (18401378158974, 18401378158977), (18535899740699, 18535899740702), (18670716136853, 18670716136856), (18805826499685, 18805826499688),
  (18941229988133, 18941229988136), (19076925767738, 19076925767741), (19212913010563, 19212913010566), (19349190895108, 19349190895111),
  (19485758606225, 19485758606228), (19622615335045, 19622615335048), (19759760278892, 19759760278895), (19897192641210, 19897192641213),
  (20034911631489, 20034911631492), (20172916465182, 20172916465185), (20311206363642, 20311206363645), (20449780554040, 20449780554043),
  (20588638269303, 20588638269306), (20727778748037, 20727778748040), (20867201234463, 20867201234466), (21006904978347, 21006904978350),
  (21146889234934, 21146889234937), (21287153264885, 21287153264888), (21427696334211, 21427696334214), (21568517714208, 21568517714211),
  (21709616681400, 21709616681403), (21850992517473, 21850992517476), (21992644509218, 21992644509221), (22134571948468, 22134571948471),
  (22276774132047, 22276774132050), (22419250361705, 22419250361708), (22561999944066, 22561999944069), (22705022190572, 22705022190575),
  (22848316417427, 22848316417430), (22991881945546, 22991881945549), (23135718100498, 23135718100501), (23279824212459, 23279824212462),
  (23424199616156, 23424199616159), (23568843650820, 23568843650823), (23713755660134, 23713755660137), (23858934992186, 23858934992189),
  (24004380999418, 24004380999421), (24150093038584, 24150093038587), (24296070470695, 24296070470698), (24442312660982, 24442312660985),
  (24588818978843, 24588818978846), (24735588797803, 24735588797806), (24882621495469, 24882621495472), (25029916453486, 25029916453489),
  (25177473057493, 25177473057496), (25325290697084, 25325290697087), (25473368765765, 25473368765768), (25621706660913, 25621706660916),
  (25770303783733, 25770303783736), (25919159539225, 25919159539228), (26068273336139, 26068273336142), (26217644586938, 26217644586941),
  (26367272707761, 26367272707764), (26517157118383, 26517157118386), (26667297242183, 26667297242186), (26817692506102, 26817692506105),
  (26968342340610, 26968342340613)
]

def supportGridRelative531d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative531d160n128[i.val]!⟩

theorem supportGridValidRelative531d160n128 : supportGridRelative531d160n128.Valid (531/371:ℚ) (531/371:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1061/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2325124860683/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1603262926283/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12325124860683/10000000000000 : ℝ) ^ (1061/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12325124860683/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1061/320:ℚ)) ⟨12325124860683, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6964193893483/5000000000000 : ℝ) ^ (1061/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6964193893483/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1061/320:ℚ)) ⟨6964193893483, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1061/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1406004623/1167100000:ℚ),(5166962913/2334200000:ℚ),(22401/31250:ℚ),(2325124860683/10000000000000:ℚ),(1603262926283/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0400_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(50000000011/50000000000:ℚ),(9821/20000000:ℚ),(244379/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_0_valid : cap_relativeHlawka330Band0Box0400_0.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_0) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(1017629487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017629487/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(244379/100000000:ℚ),(244379/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_1_valid : cap_relativeHlawka330Band0Box0400_1.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_1) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997559087009/10000000000000:ℚ),(109913/25000000:ℚ),(244361/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_2_valid : cap_relativeHlawka330Band0Box0400_2.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_2) (p:=(1061/320:ℚ)) (caps:=![⟨(1017629487/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017629487/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975791126407/10000000000000:ℚ),(2181089/100000000:ℚ),(122103/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_3_valid : cap_relativeHlawka330Band0Box0400_3.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_3) (p:=(1061/320:ℚ)) (caps:=![⟨(2026386379/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001407/10000000000000:ℚ),(606367/50000000:ℚ),(244379/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_4_valid : cap_relativeHlawka330Band0Box0400_4.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_4) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975791126407/10000000000000:ℚ),(122103/50000000:ℚ),(2181089/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_5_valid : cap_relativeHlawka330Band0Box0400_5.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_5) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001407/10000000000000:ℚ),(244379/100000000:ℚ),(606367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_6_valid : cap_relativeHlawka330Band0Box0400_6.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_6) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975791126407/10000000000000:ℚ),(1211881/100000000:ℚ),(2181089/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_7_valid : cap_relativeHlawka330Band0Box0400_7.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_7) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(2026386379/2000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001407/10000000000000:ℚ),(606367/50000000:ℚ),(606367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_8_valid : cap_relativeHlawka330Band0Box0400_8.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_8) (p:=(1061/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0400_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975791126407/10000000000000:ℚ),(2181089/100000000:ℚ),(1211881/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0400_9_valid : cap_relativeHlawka330Band0Box0400_9.Valid (1061/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0400_9) (p:=(1061/320:ℚ)) (caps:=![⟨(2026386379/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2026386379/2000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50438811609/5000000000000:ℚ),(50438811609/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0400 : ChartReplay 128 65 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative531d160n128 (by decide) (531/371:ℚ) 320310672779970686827688813525900574294891332787607802998591554684607037611372315861321565678497594327743958209200578265530232855729237358589058422157724548609942561139627528711711847267168346411808954492659716243975401616468059014713545363445406412728026116572840667488950078748141116208564503106855879944287812737417521175109372090889165112231086972075234468817835824538702170926171059946822495893225799196832875152815481925820485391552287836179122549784602894315115012021799583562726639165370902012861789253838560020504181734759104507019511843072408891777050580645026963283515369322244540298965835923303400033076969540067867155998069880696150816999363460906885117821102168043499473247068142893521733500545717325017581374389611710556083614780372359615106855082524991427252969641680992303381652755749922367915571013301157350193935288038561146227571006620367295964613688841862349469501372915995707338997302677692553631598611541788969240724973407007495610695047419272400735123277891071194637394488967387987379287135896907120108626933300198678986595029834028426402435388811630435383679459313026812060415947644056720191432217570063245518656202824716613084133927736797825389047878798240114614062325074534609020482118110927839932938689455584301114576987109872984461034117029344089069501405332882081624074876842698815977471591037991930738182420916874436070209293509507896341440226429047325707816519910835895441089449400104784369628617994951938910110389382484208130279016834835774751121437086545404048952339173355514151331247716845103539779111935935369046134157774870634945193455994905402103540946549137418141983144584646555083185524609967856556710172801511301554722912138330288576420851124 j.val
  caps := ![cap_relativeHlawka330Band0Box0400_0,cap_relativeHlawka330Band0Box0400_1,cap_relativeHlawka330Band0Box0400_2,cap_relativeHlawka330Band0Box0400_3,cap_relativeHlawka330Band0Box0400_4,cap_relativeHlawka330Band0Box0400_5,cap_relativeHlawka330Band0Box0400_6,cap_relativeHlawka330Band0Box0400_7,cap_relativeHlawka330Band0Box0400_8,cap_relativeHlawka330Band0Box0400_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0400_0 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670956494592703871788382696728361034221834762970056742659688851896437081747630331911515864031237088335167051428923383546731543381992170588891512755885882030859384375236390306264484872602033085246970984876603952212834085445805684473351925580669057 (-1542062681003582612071173/364718750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_1 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670807532192151081718131998229909291440084289672882315875956341275718971884851020030271211894028699379811464417873488946557801461079121597147509282202158130913300180709481484794658174329592897952644924012741019602779876530831481625476094922260738 (-771000053043279554561901/182359375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_2 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670967590585471195128831381058250666202076805077379412769081882058156687428486141450613358462657501456476549243036584366093003817448939923866378337367543152949238276556756963784903712223534450491676065388674053058704937311968323407949828474994946 (-1542067345805047963857459/364718750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_3 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3667783535552977356535705420652187812027562114230121054735488223974019958006039794891749156751729525971365677299684018200259263388008322904218410898033402917928557391200062387287884119636630269488342795300500437465085573172165234511830869088076033 (-385182448705357127170791/91179687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_4 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670605043347614713039628370149180007502166114304807181407908588013042817655292294831278330349954304594502646309266105107976766307547339019793096503086539382475779854744097647970798396142651449535566971208017283942454657897979172644553172497137921 (-123353204647268727213/29177500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_5 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3669604059774741736912025156751518207409351993537321054573696038026778087281783384431264694220291104829319279280543660921927896498852610836964438905272024697060891130615123577332338434660385046108884720674410002820083895115858766658008803675246722 (-98655651772001492469/23342000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_6 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670028859178592920351220471009232813795547643170512532760480987744240597796755522746452117320401830308657753585916418220527139487578216468462184087463045100135878873983711665485099931576155038248761889173761604136750635556995351948969843453788422 (-770836496824691826750957/182359375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_7 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3668281214270825213449287133656234270300161330733378751737087230320078392116924696158560789932460974393154307538630286572944952327086633087942520518250774683390829894232826440777626719361392104002940327065562287765353229620496761500909139041911046 (-1540938872368178151444453/364718750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_8 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3670020758582933590278489160333395395930920068920046219657727400251401754466456428578630331819563225574591441572965636684618330809791132845814578755114397129210668558349940990398170613647448922550613858497434049151891650552624887441403284523028608 (-61666784193244254549/14588750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_9 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3664084454546337459576822268716519223509975078487891140531438363856118172687222788675505314318396334927908227825168951647444386094993851769489325575203696914590808969168777232727842548546418822630874202390415889220462654066257942617003101151461504 (-153917592481724740435263/36471875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_10 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3669521464955340964189638883182608414202175975523087716820756827149315800365157806718462660625016478702921383393434131634765904159633901577027769445518057610864788795921632737104387516923215165577429783014947358390458671029347852944478450104881280 (-192682482640474485466167/45589843750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_11 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3667794449217224992850537494589871682174553428487396973176848689985141375801033495170483996565147909906680311939822706923809230663191355028054403203164136148902581874225508732152414610755377352087551739080889218378561358643881858109727631869882496 (-246517502958081893559/58355000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0400_12 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3669901567824945838979749354418895960444121880453783073155596542090526176256165153230001816409249071801496037171460709927427234660388142029573075461238371665824919284649708368229678004994270641740620013012905692892869398185055959235141914629521536 (-192702444746540590966167/45589843750000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0400 : ChartTree 65 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0400_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0400_1)
                  (.leaf leaf_relativeHlawka330Band0Box0400_2)))
              (.leaf leaf_relativeHlawka330Band0Box0400_3))
            (.leaf leaf_relativeHlawka330Band0Box0400_4))
          (.leaf leaf_relativeHlawka330Band0Box0400_5))
        (.leaf leaf_relativeHlawka330Band0Box0400_6))
      (.leaf leaf_relativeHlawka330Band0Box0400_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0400_8)
            (.leaf leaf_relativeHlawka330Band0Box0400_9))
          (.leaf leaf_relativeHlawka330Band0Box0400_10))
        (.leaf leaf_relativeHlawka330Band0Box0400_11))
      (.leaf leaf_relativeHlawka330Band0Box0400_12))

private def supportIndex_relativeHlawka330Band0Box0400 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0400_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0400.support (supportIndex_relativeHlawka330Band0Box0400 0 (by decide) j)).witness).Valid supportGridRelative531d160n128 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0400_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band0Box0400.support (supportIndex_relativeHlawka330Band0Box0400 64 (by decide) j)).witness).Valid supportGridRelative531d160n128 (531/371:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0400 : ∀ j, ((model_relativeHlawka330Band0Box0400.support j).witness).Valid supportGridRelative531d160n128 (531/371:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0400 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0400_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0400 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0400_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0400_0_valid : leaf_relativeHlawka330Band0Box0400_0.Valid model_relativeHlawka330Band0Box0400 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0400_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_1_valid : leaf_relativeHlawka330Band0Box0400_1.Valid model_relativeHlawka330Band0Box0400 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0400_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_2_valid : leaf_relativeHlawka330Band0Box0400_2.Valid model_relativeHlawka330Band0Box0400 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0400_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_3_valid : leaf_relativeHlawka330Band0Box0400_3.Valid model_relativeHlawka330Band0Box0400 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0400_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_4_valid : leaf_relativeHlawka330Band0Box0400_4.Valid model_relativeHlawka330Band0Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0400_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_5_valid : leaf_relativeHlawka330Band0Box0400_5.Valid model_relativeHlawka330Band0Box0400 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0400_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_6_valid : leaf_relativeHlawka330Band0Box0400_6.Valid model_relativeHlawka330Band0Box0400 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0400_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_7_valid : leaf_relativeHlawka330Band0Box0400_7.Valid model_relativeHlawka330Band0Box0400 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0400_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_8_valid : leaf_relativeHlawka330Band0Box0400_8.Valid model_relativeHlawka330Band0Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0400_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_9_valid : leaf_relativeHlawka330Band0Box0400_9.Valid model_relativeHlawka330Band0Box0400 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0400_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_10_valid : leaf_relativeHlawka330Band0Box0400_10.Valid model_relativeHlawka330Band0Box0400 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0400_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_11_valid : leaf_relativeHlawka330Band0Box0400_11.Valid model_relativeHlawka330Band0Box0400 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0400_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0400_12_valid : leaf_relativeHlawka330Band0Box0400_12.Valid model_relativeHlawka330Band0Box0400 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0400) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0400_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0400 : tree_relativeHlawka330Band0Box0400.Valid model_relativeHlawka330Band0Box0400 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0400_0_valid,⟨leaf_relativeHlawka330Band0Box0400_1_valid,leaf_relativeHlawka330Band0Box0400_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0400_3_valid⟩,leaf_relativeHlawka330Band0Box0400_4_valid⟩,leaf_relativeHlawka330Band0Box0400_5_valid⟩,leaf_relativeHlawka330Band0Box0400_6_valid⟩,leaf_relativeHlawka330Band0Box0400_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0400_8_valid,leaf_relativeHlawka330Band0Box0400_9_valid⟩,leaf_relativeHlawka330Band0Box0400_10_valid⟩,leaf_relativeHlawka330Band0Box0400_11_valid⟩,leaf_relativeHlawka330Band0Box0400_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0400 (p : ℝ) (hpa : (1061/320 : ℝ)≤p) (hpb : p≤(531/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1406004623/1167100000 : ℝ) (5166962913/2334200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0400.orders model_relativeHlawka330Band0Box0400.signs := by
    simpa only [model_relativeHlawka330Band0Box0400,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0400.orders model_relativeHlawka330Band0Box0400.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0400.orders model_relativeHlawka330Band0Box0400.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0400.caps j).Valid (1061/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0400_0_valid
    · exact cap_relativeHlawka330Band0Box0400_1_valid
    · exact cap_relativeHlawka330Band0Box0400_2_valid
    · exact cap_relativeHlawka330Band0Box0400_3_valid
    · exact cap_relativeHlawka330Band0Box0400_4_valid
    · exact cap_relativeHlawka330Band0Box0400_5_valid
    · exact cap_relativeHlawka330Band0Box0400_6_valid
    · exact cap_relativeHlawka330Band0Box0400_7_valid
    · exact cap_relativeHlawka330Band0Box0400_8_valid
    · exact cap_relativeHlawka330Band0Box0400_9_valid
  have hExtra : model_relativeHlawka330Band0Box0400.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0400.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0400,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0400.signs i (model_relativeHlawka330Band0Box0400.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0400 p (1061/320 : ℝ) (531/160:ℚ) (531/371:ℚ) supportGridRelative531d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative531d160n128,support_relativeHlawka330Band0Box0400,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0400 valid_relativeHlawka330Band0Box0400
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1061/320 : ℝ)≤p) (hb : p≤(531/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1406004623/1167100000 : ℝ) (5166962913/2334200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0400 p ha hb X h he ht

#print axioms solution
