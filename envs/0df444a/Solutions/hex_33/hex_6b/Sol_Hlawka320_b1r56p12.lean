-- Prove2me | solution 1 for Hlawka320.b1r56p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:41:02.644343+00:00
-- url     : https://prove2.me/submissions/cb0d84aa-8b57-4576-9957-7341c8b93166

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

def gridExponentsRelative2083d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112970135307, 10112970135310), (10226329349595, 10226329349598), (10340075974492, 10340075974495),
  (10454208361479, 10454208361482), (10568724881512, 10568724881515), (10683623924643, 10683623924646), (10798903899657, 10798903899660),
  (10914563233714, 10914563233717), (11030600372005, 11030600372008), (11147013777416, 11147013777419), (11263801930195, 11263801930198),
  (11380963327640, 11380963327643), (11498496483779, 11498496483782), (11616399929070, 11616399929073), (11734672210106, 11734672210109),
  (11853311889324, 11853311889327), (11972317544723, 11972317544726), (12091687769591, 12091687769594), (12211421172235, 12211421172238),
  (12331516375721, 12331516375724), (12451972017618, 12451972017621), (12572786749748, 12572786749751), (12693959237944, 12693959237947),
  (12815488161811, 12815488161814), (12937372214498, 12937372214501), (13059610102463, 13059610102466), (13182200545262, 13182200545265),
  (13305142275325, 13305142275328), (13428434037748, 13428434037751), (13552074590086, 13552074590089), (13676062702150, 13676062702153),
  (13800397155813, 13800397155816), (13925076744811, 13925076744814), (14050100274561, 14050100274564), (14175466561972, 14175466561975),
  (14301174435267, 14301174435270), (14427222733804, 14427222733807), (14553610307906, 14553610307909), (14680336018688, 14680336018691),
  (14807398737896, 14807398737899), (14934797347743, 14934797347746), (15062530740750, 15062530740753), (15190597819591, 15190597819594),
  (15318997496942, 15318997496945), (15447728695330, 15447728695333), (15576790346989, 15576790346992), (15706181393719, 15706181393722),
  (15835900786742, 15835900786745), (15965947486566, 15965947486569), (16096320462854, 16096320462857), (16227018694287, 16227018694290),
  (16358041168441, 16358041168444), (16489386881655, 16489386881658), (16621054838912, 16621054838915), (16753044053713, 16753044053716),
  (16885353547959, 16885353547962), (17017982351838, 17017982351841), (17150929503706, 17150929503709), (17284194049974, 17284194049977),
  (17417775045002, 17417775045005), (17551671550989, 17551671550992), (17685882637864, 17685882637867), (17820407383185, 17820407383188),
  (17955244872037, 17955244872040), (18090394196928, 18090394196931), (18225854457697, 18225854457700), (18361624761411, 18361624761414),
  (18497704222272, 18497704222275), (18634091961525, 18634091961528), (18770787107367, 18770787107370), (18907788794855, 18907788794858),
  (19045096165819, 19045096165822), (19182708368775, 19182708368778), (19320624558839, 19320624558842), (19458843897647, 19458843897650),
  (19597365553269, 19597365553272), (19736188700127, 19736188700130), (19875312518922, 19875312518925), (20014736196549, 20014736196552),
  (20154458926026, 20154458926029), (20294479906414, 20294479906417), (20434798342747, 20434798342750), (20575413445958, 20575413445961),
  (20716324432803, 20716324432806), (20857530525799, 20857530525802), (20999030953148, 20999030953151), (21140824948672, 21140824948675),
  (21282911751746, 21282911751749), (21425290607231, 21425290607234), (21567960765410, 21567960765413), (21710921481924, 21710921481927),
  (21854172017711, 21854172017714), (21997711638943, 21997711638946), (22141539616963, 22141539616966), (22285655228231, 22285655228234),
  (22430057754261, 22430057754264), (22574746481565, 22574746481568), (22719720701594, 22719720701597), (22864979710685, 22864979710688),
  (23010522810004, 23010522810007), (23156349305494, 23156349305497), (23302458507818, 23302458507821), (23448849732308, 23448849732311),
  (23595522298918, 23595522298921), (23742475532163, 23742475532166), (23889708761079, 23889708761082), (24037221319167, 24037221319170),
  (24185012544348, 24185012544351), (24333081778913, 24333081778916), (24481428369477, 24481428369480), (24630051666932, 24630051666935),
  (24778951026401, 24778951026404), (24928125807192, 24928125807195), (25077575372757, 25077575372760), (25227299090644, 25227299090647),
  (25377296332458, 25377296332461), (25527566473813, 25527566473816), (25678108894297, 25678108894300), (25828922977423, 25828922977426),
  (25980008110596, 25980008110599), (26131363685068, 26131363685071), (26282989095898, 26282989095901), (26434883741916, 26434883741919),
  (26587047025685, 26587047025688), (26739478353458, 26739478353461), (26892177135146, 26892177135149), (27045142784279, 27045142784282),
  (27198374717969, 27198374717972)
]

def supportGridRelative2083d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2083d640n128[i.val]!⟩

theorem supportGridValidRelative2083d640n128 : supportGridRelative2083d640n128.Valid (2083/1443:ℚ) (2083/1443:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1041/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2374727307037/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1642609717317/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12374727307037/10000000000000 : ℝ) ^ (1041/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12374727307037/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1041/320:ℚ)) ⟨12374727307037, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7008668512177/5000000000000 : ℝ) ^ (1041/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7008668512177/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1041/320:ℚ)) ⟨7008668512177, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1041/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1599753767/1353300000:ℚ),(510469613/225550000:ℚ),(71317/100000:ℚ),(2374727307037/10000000000000:ℚ),(1642609717317/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560120_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004381/10000000000000:ℚ),(29759/50000000:ℚ),(283629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_0_valid : cap_relativeHlawka320Band1BoxCap560120_0.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_0) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(605086113/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/5000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004381/10000000000000:ℚ),(283629/100000000:ℚ),(283629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_1_valid : cap_relativeHlawka320Band1BoxCap560120_1.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_1) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249649825769/1250000000000:ℚ),(507741/100000000:ℚ),(141803/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_2_valid : cap_relativeHlawka320Band1BoxCap560120_2.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_2) (p:=(1041/320:ℚ)) (caps:=![⟨(605086113/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/5000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973402717429/10000000000000:ℚ),(602853/25000000:ℚ),(283403/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_3_valid : cap_relativeHlawka320Band1BoxCap560120_3.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_3) (p:=(1041/320:ℚ)) (caps:=![⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004381/10000000000000:ℚ),(1347521/100000000:ℚ),(283629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_4_valid : cap_relativeHlawka320Band1BoxCap560120_4.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_4) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973402717429/10000000000000:ℚ),(283403/100000000:ℚ),(602853/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_5_valid : cap_relativeHlawka320Band1BoxCap560120_5.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_5) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004381/10000000000000:ℚ),(283629/100000000:ℚ),(1347521/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_6_valid : cap_relativeHlawka320Band1BoxCap560120_6.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_6) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973402716881/10000000000000:ℚ),(602853/25000000:ℚ),(1346451/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_7_valid : cap_relativeHlawka320Band1BoxCap560120_7.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_7) (p:=(1041/320:ℚ)) (caps:=![⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(27501957043/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973402716881/10000000000000:ℚ),(1346451/100000000:ℚ),(602853/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_8_valid : cap_relativeHlawka320Band1BoxCap560120_8.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_8) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(27501957043/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560120_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1347521/100000000:ℚ),(1347521/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560120_9_valid : cap_relativeHlawka320Band1BoxCap560120_9.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560120_9) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(27501957043/2500000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(27501957043/2500000000000:ℚ),(27501957043/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560120 : ChartReplay 128 57 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2083d640n128 (by decide) (2083/1443:ℚ) 252046191613758776221743166621704056090066211703480097756647173278143387082550310189026607218741107720518347488543401217175369903023369858607731757731100612507113987806378325304101942570381607935565160185976151004375698331151304868554960424909717661914748655415907875830973407695761604373071300219387240601913407772309825619224454241260923201631023652917991678802139450181943886091131737598351571668489826989351306376798196518597015457400626688950743707101679242725774582002564159703133715792218237470025920609360184821602970540555416457939310429089867154724501991314107730415060513271411015387586358657957212135320767292027885024101168327631667030503589264481973848755257929624873184026462968823406388464581386412279610512007477915587298089189513218520499314162570403530861432024477625403092455853238113390063425658912990153798969815050128244041947357400663388813500262730873920732922160226514836615922506394333728177169685209745773080528858510393030154756802758473953889471483046365800220950228973545231504749119029756448411662979883988933540972335968610154246961794508823932349331781927804100650254649851448381045593622893638988718879049814355787101886066353581645233614008812186074648097681639149769346805710457499163594268141709291576833935371212550393303313609187274632085885425622952742636236257083373892907559369782171385945261311560961092464743857835828801106824547217715766776947184487364371799847258116052720243447625410969524491565483300997806122693085655616947489 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560120_0,cap_relativeHlawka320Band1BoxCap560120_1,cap_relativeHlawka320Band1BoxCap560120_2,cap_relativeHlawka320Band1BoxCap560120_3,cap_relativeHlawka320Band1BoxCap560120_4,cap_relativeHlawka320Band1BoxCap560120_5,cap_relativeHlawka320Band1BoxCap560120_6,cap_relativeHlawka320Band1BoxCap560120_7,cap_relativeHlawka320Band1BoxCap560120_8,cap_relativeHlawka320Band1BoxCap560120_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560120_0 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3553359808805337051746562435901252877349096533208673169872190082486860555855085512455662006934660486724106181583366431557203186464182994644132496619713656566189538953120343521009490165971563653544053712829964493342246538651026692613964791783944322 (-46154784301343915187/11277500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_1 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3553243196693556305948450152384668834326832565202089493824699743347481991352774978191333770136729328866543887233382463348375045923684203316875468892334909042421836900953640442899783578627344493660295104265361242002667484836149964901636448686399746 (-4615326888522103956394893/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_2 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3550458336931367796213970797803986833405529143409217236402512621154922224515050083812878264866166822231482622944202893762903320518159750406666755722119846531758295411119097533354472658360604178324706790023888814360475363796526024971727723373224193 (-4611709663798587605044893/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_3 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3548503957529249336419838172454511225909837158955452303890007805958592734187340263329899418227697733147324195554389714255920113871867290233443677176175557208836099774064847822245543435867431597679056700436129629647182989583158152694598399823929601 (-4609171153312458294221061/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_4 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3551872971821461531758677228013574622013630635192453116724833119198498708358498452897153707566546713103251918837870385255891660490278211353965341301185827788046564305794767784305329236663635600392941502854361466568172345314330232142577414095310978 (-461354706066141810841707/112775000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_5 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3551787720215060093764030509953128984397170143474434382263610563167550969650411258654409117857642509588873007954866043976403964371338325553224581184780591471201562732052069880667499683258411307149347111466473269747271035072886300722951398026600710 (-4613436492262826200119627/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_6 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3551851326821486404440431293746247669885796324313300832515765956315921611335430210157121640255598159825513492168850333956877100342415905690975760513908328601901454122272041616609088618696007147114096799242630550416689410691432549847984288476127494 (-4613519037624160724044893/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_7 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3552471321929086942762029318088959852503782335841273244554536625488861968642825444977754406428477209609019395020480697541312223372654400054620936051498883858069697866060100866630171664775039919007780439920678011865403686742494542200531824467312768 (-23071621392378531201/5638750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_8 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3547694028198037022183722994295027391820903017570040834579187257042142285041092158133972831331526985695245208248737192380374902368270847332810541990127842599068782886397246053736412092048353387363175759087386995599839935686457083623967364768780416 (-4608119054303358124465323/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_9 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3550757954783013636471754097173465635008024701873775808881732123025613029958734702247023501621361527744200971715480279033116112464386527216839173244345817106689276331091827600398073638065037429125915429447558207860120393671881129164707767360790656 (-4612098841874575907567607/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_10 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3547564444714429298453201291411982948414163184419917604492697238669665544438630013604256278171480753050846934746510524391552528346686126775847919477132723310950025232969052080391657048919847037403691885650314815065011159089484245120150223451136128 (-184318027752800955129/45110000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560120_11 : ReplayLeaf 57 10 := (decodeReplayLeaf 16 3552382059095253376280507250982208358322756538602430634318811998878266853382623378955674228151662728506429549689222468399991117814002693895380813562053549098227473015591496961245416015685956019773426466883718428530135538413195858808688406533558400 (-4614208345435190411082393/1127750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560120 : ChartTree 57 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 false
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560120_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap560120_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap560120_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560120_3))
          (.leaf leaf_relativeHlawka320Band1BoxCap560120_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap560120_5))
      (.leaf leaf_relativeHlawka320Band1BoxCap560120_6))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560120_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560120_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560120_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560120_10))
      (.leaf leaf_relativeHlawka320Band1BoxCap560120_11))

private theorem support_relativeHlawka320Band1BoxCap560120 : ∀ j, ((model_relativeHlawka320Band1BoxCap560120.support j).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560120_0_valid : leaf_relativeHlawka320Band1BoxCap560120_0.Valid model_relativeHlawka320Band1BoxCap560120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560120_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_1_valid : leaf_relativeHlawka320Band1BoxCap560120_1.Valid model_relativeHlawka320Band1BoxCap560120 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560120_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_2_valid : leaf_relativeHlawka320Band1BoxCap560120_2.Valid model_relativeHlawka320Band1BoxCap560120 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560120_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_3_valid : leaf_relativeHlawka320Band1BoxCap560120_3.Valid model_relativeHlawka320Band1BoxCap560120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560120_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_4_valid : leaf_relativeHlawka320Band1BoxCap560120_4.Valid model_relativeHlawka320Band1BoxCap560120 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560120_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_5_valid : leaf_relativeHlawka320Band1BoxCap560120_5.Valid model_relativeHlawka320Band1BoxCap560120 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560120_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_6_valid : leaf_relativeHlawka320Band1BoxCap560120_6.Valid model_relativeHlawka320Band1BoxCap560120 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560120_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_7_valid : leaf_relativeHlawka320Band1BoxCap560120_7.Valid model_relativeHlawka320Band1BoxCap560120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560120_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_8_valid : leaf_relativeHlawka320Band1BoxCap560120_8.Valid model_relativeHlawka320Band1BoxCap560120 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560120_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_9_valid : leaf_relativeHlawka320Band1BoxCap560120_9.Valid model_relativeHlawka320Band1BoxCap560120 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560120_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_10_valid : leaf_relativeHlawka320Band1BoxCap560120_10.Valid model_relativeHlawka320Band1BoxCap560120 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560120_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560120_11_valid : leaf_relativeHlawka320Band1BoxCap560120_11.Valid model_relativeHlawka320Band1BoxCap560120 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560120) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560120_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560120 : tree_relativeHlawka320Band1BoxCap560120.Valid model_relativeHlawka320Band1BoxCap560120 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560120_0_valid,leaf_relativeHlawka320Band1BoxCap560120_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560120_7_valid,leaf_relativeHlawka320Band1BoxCap560120_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560120_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560120 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560120.orders model_relativeHlawka320Band1BoxCap560120.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560120,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560120.orders model_relativeHlawka320Band1BoxCap560120.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560120.orders model_relativeHlawka320Band1BoxCap560120.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560120.caps j).Valid (1041/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560120_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560120.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560120.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560120,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560120.signs i (model_relativeHlawka320Band1BoxCap560120.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560120 p (1041/320 : ℝ) (2083/640:ℚ) (2083/1443:ℚ) supportGridRelative2083d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2083d640n128,support_relativeHlawka320Band1BoxCap560120,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560120 valid_relativeHlawka320Band1BoxCap560120
private def model_relativeHlawka320Band1BoxCap560121 : ChartReplay 128 102 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2083d640n128 (by decide) (2083/1443:ℚ) 2512982605453741232242800215709191425751555591672160184008688832363143150268846127084448423215670593502463600551775929488420925782222942357296403293995551060974960308330107092584354338326513425677203219308646475496043062015259276145410954049076476748851695849408295219465919105435127913877844542618541839782859222693178924219649081783616047141796907939134033827077057846499706491063366450092526733675788761556317298498056540752767719085213833893316063627392146384623266015124800579649442095894866219583717984326623225031171196573844767423360462640063026873025502570697535927083741618193087582203782070026055729930471648495737182791148031629110136345639598671747731964170329236316501765029498199037775929158095289623857771103129757314065906053159733941434181745294872686039734249645811223956059946727949975639616622625973103586066449326967857555910345139248439504762040292856721246770379756451488795089739683912402811295920017227996219259241162630004112695838829326060411594174348295121365229871389273246676355712187993743212541996601497085589610127038304320948294381495522622510982282126451815087437480205635652902484236647879646066725180149216087313059100771305667429101891558739814282690957141591013989921269019434216422760304971390106817043590163872903683180667029446683121846052847315572527947637110418182088585391551585397633995181158834282211782120470560910950961036833721947554506860984760733718702436414760790448440006894227441209005817752241134583355088664324092587803977992595668242864067777151296865758620241933924932307566977235348962438149301905795719666435418789755475124979757226727426531750191403764071141217220866349639151104512986686386693747641640317553395652074503516006945522650587975051957576124276871389800066790483980958255357534277159852318595915868301351107797354405922421186730868392263639511033557630085902678191974590723989055842470015301267680323679100416343987165004651262438467346078589361344294337152666714293366529720120250585151812557507274494265583006553803348987891298881160900792207394232186839525638151107006841721422072556864854470930070854233606069541481295644089232867154262022830215387268024346258911769011910504191461687573426627357726289362746596341130419594474527037728846048417930912862234112532649629931579399881823570206747915659330445184261289731292226608193132733277197267432477106619309638946274180785960570470110421808834196895757814121341270033104491415877668428712266267470796109425031969742979564016202461023367354394206043834861214260445887856206165370246756143547374755927478089748385596747443724756368249445258314066946561089132917718021423317364385561873159845452583089363324216320 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560120_0,cap_relativeHlawka320Band1BoxCap560120_1,cap_relativeHlawka320Band1BoxCap560120_2,cap_relativeHlawka320Band1BoxCap560120_5,cap_relativeHlawka320Band1BoxCap560120_6,cap_relativeHlawka320Band1BoxCap560120_3,cap_relativeHlawka320Band1BoxCap560120_4,cap_relativeHlawka320Band1BoxCap560120_7,cap_relativeHlawka320Band1BoxCap560120_9,cap_relativeHlawka320Band1BoxCap560120_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560121_0 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3553082695502401774215204391144051022824831203388742295254257912745551256472944247160112574668110263036025913720395030021479580009513491147986215324569979372003347222840131337385256464673266604804520157950469255606972033000243719607539810993840257 (-4615118557799769808559679/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_1 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3553288362072566538365473786607682604272719943736968633975845011138602199992613446334966222605322954039534233931129440298498241375136491703492504567995578017030607567351896471026502097982813242214438654399305652698390102373924579513674292228219138 (-576923205467912029954443/140968750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_2 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3553141249004140656070528215611814020301706655602954064368634510610780301509111922795804868257538939793902513322083988983151187439229284294826451038054094058676595267857969817863790347725284816999838781854978902310600157144311983348733961340674306 (-4615194480526713172405107/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_3 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3553245462776585774271850825862758274783066116662161090283357555296782988279949109989739014998786296136490439759784244904031902472536736776520911096846044334434645734731260198906537313657850282676028742291620328920567327110574276722322977711939842 (-92306596504941365007/22555000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_4 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3548564125940733845266713551677573757251104122837631856381740944799660335136320103909316523800021601942758991319396308703664548639155403198734649365647107772730086090730875677498411300878324220645312079233385932476560921627004114826093889615224962 (-4609249226911711075238037/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_5 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3553308913101424114646353288668028023701588581780734550875742868987803690139220951923225616153722517529474681937780917021331664497433481104887641062927993740521801500292100125601053192053072617540699451795286510361947043566097963896875513239527681 (-2307706108531203765057393/563875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_6 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3552296729348057802921153711840408233134803316849433354107535262603851925099758944834752963340130582466990143178040569493681807461465856165985078447384518759058276882007833871181885506575394568480612456241211902265580801336721343013210210116841600 (-4614097666026755170802823/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_7 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3551106957616553405680733356863652502655294753794333731635597348025121952916042037980046036861161985326515938819227798062350627690849565999525192046232830344584581859416119053436783748661799699506148659773345940070795388795296538177798687832690816 (-4612552121444993674370967/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_8 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3549265752131274873196782519863470285953034393979414846730101160206411882778548156321233184410104906132800585394622369861702168519399211056905102716922839925392404301519089261525769549771053276900315391832906632929093269230447638730256468453183616 (-4610160544219413359195967/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_9 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3552008832615531637904694752007649217334837115597676901272406159901214607202582259071674755752817147047627502228703698165312605398694470332447321861834410999697778313941298073084617180518330719255641279044676185859778208513746985210923603228320001 (-4613723565880337298622179/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_10 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3551835854944247380177234682046116485852704854217982690042454149481149317670218018924955736444204236332470505184277672165228851234539016726102093764793960732783884457549774984184825917045849930764497669482775578637575755290579837658641616811811077 (-1153374735486738308845161/281937500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_11 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3551424547850850601474287966790915456935761713326004870101781753587130244411623491007516691385048471471745964696309296135375149586238515589152376047310539565800607706787642499018182889131932683683668184092570581569600019009836375676012371804905734 (-4612964640752717043366753/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_12 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3552082206821224864791936038542168765849521138359206371396655991595425355970079026242819063800861537651587414464724508362415511941368732080778419171046224388623664572596725779062050267761191582936847937755881238512260891206508401980499940877742210 (-4613818893315838510067607/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_13 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550759934349798395399894097082249274776445677639120111511480466347681442354757694744827850583390626266509332094998518135514484505114655196082961250572617443491742850369396986685657869030778655121374423881361924055952091269032745960745153167708290 (-1153025348450837320636089/281937500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_14 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3551921940052453309994747911676834387666357239459713506511132149068091737935881370283758900957374343890265600578900192356992424111829064521404322608012455993122790015289408646532683519016814236672400214448683900411298795012620889216453365497442434 (-4613610758530615144255107/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560121_15 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3550951743952469225615223282267801661684484381304640199925926146958882703667830177370131665199149812223301827739383273540385048551310098211252397542311834330218062507864528806053615215934668814057309366532950534338419116627972666997243597959274626 (-57654381335833199388867/14096875000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560121 : ChartTree 102 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560121_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560121_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560121_2)
                    (.leaf leaf_relativeHlawka320Band1BoxCap560121_3))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560121_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560121_5))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560121_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560121_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560121_8)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560121_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560121_10)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560121_11))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560121_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560121_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560121_14))
      (.leaf leaf_relativeHlawka320Band1BoxCap560121_15))

private def supportIndex_relativeHlawka320Band1BoxCap560121 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560121_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560121.support (supportIndex_relativeHlawka320Band1BoxCap560121 0 (by decide) j)).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560121_through102 : ∀ j : Fin 38, ((model_relativeHlawka320Band1BoxCap560121.support (supportIndex_relativeHlawka320Band1BoxCap560121 64 (by decide) j)).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560121 : ∀ j, ((model_relativeHlawka320Band1BoxCap560121.support j).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560121 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560121_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560121 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560121_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560121_0_valid : leaf_relativeHlawka320Band1BoxCap560121_0.Valid model_relativeHlawka320Band1BoxCap560121 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560121_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_1_valid : leaf_relativeHlawka320Band1BoxCap560121_1.Valid model_relativeHlawka320Band1BoxCap560121 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560121_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_2_valid : leaf_relativeHlawka320Band1BoxCap560121_2.Valid model_relativeHlawka320Band1BoxCap560121 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560121_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_3_valid : leaf_relativeHlawka320Band1BoxCap560121_3.Valid model_relativeHlawka320Band1BoxCap560121 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560121_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_4_valid : leaf_relativeHlawka320Band1BoxCap560121_4.Valid model_relativeHlawka320Band1BoxCap560121 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560121_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_5_valid : leaf_relativeHlawka320Band1BoxCap560121_5.Valid model_relativeHlawka320Band1BoxCap560121 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560121_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_6_valid : leaf_relativeHlawka320Band1BoxCap560121_6.Valid model_relativeHlawka320Band1BoxCap560121 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560121_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_7_valid : leaf_relativeHlawka320Band1BoxCap560121_7.Valid model_relativeHlawka320Band1BoxCap560121 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560121_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_8_valid : leaf_relativeHlawka320Band1BoxCap560121_8.Valid model_relativeHlawka320Band1BoxCap560121 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560121_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_9_valid : leaf_relativeHlawka320Band1BoxCap560121_9.Valid model_relativeHlawka320Band1BoxCap560121 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560121_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_10_valid : leaf_relativeHlawka320Band1BoxCap560121_10.Valid model_relativeHlawka320Band1BoxCap560121 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560121_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_11_valid : leaf_relativeHlawka320Band1BoxCap560121_11.Valid model_relativeHlawka320Band1BoxCap560121 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560121_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_12_valid : leaf_relativeHlawka320Band1BoxCap560121_12.Valid model_relativeHlawka320Band1BoxCap560121 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560121_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_13_valid : leaf_relativeHlawka320Band1BoxCap560121_13.Valid model_relativeHlawka320Band1BoxCap560121 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560121_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_14_valid : leaf_relativeHlawka320Band1BoxCap560121_14.Valid model_relativeHlawka320Band1BoxCap560121 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560121_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560121_15_valid : leaf_relativeHlawka320Band1BoxCap560121_15.Valid model_relativeHlawka320Band1BoxCap560121 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560121) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560121_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560121 : tree_relativeHlawka320Band1BoxCap560121.Valid model_relativeHlawka320Band1BoxCap560121 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560121_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560121_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560121_2_valid,leaf_relativeHlawka320Band1BoxCap560121_3_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560121_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560121_5_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560121_6_valid,leaf_relativeHlawka320Band1BoxCap560121_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560121_8_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560121_9_valid,leaf_relativeHlawka320Band1BoxCap560121_10_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560121_11_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560121_12_valid,leaf_relativeHlawka320Band1BoxCap560121_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560121_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560121_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560121 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560121.orders model_relativeHlawka320Band1BoxCap560121.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560121,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560121.orders model_relativeHlawka320Band1BoxCap560121.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560121.orders model_relativeHlawka320Band1BoxCap560121.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560121.caps j).Valid (1041/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560120_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560121.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560121.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560121,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560121.signs i (model_relativeHlawka320Band1BoxCap560121.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560121 p (1041/320 : ℝ) (2083/640:ℚ) (2083/1443:ℚ) supportGridRelative2083d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2083d640n128,support_relativeHlawka320Band1BoxCap560121,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560121 valid_relativeHlawka320Band1BoxCap560121
private def cap_relativeHlawka320Band1BoxCap560122_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000004381/10000000000000:ℚ),(283629/100000000:ℚ),(29759/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560122_0_valid : cap_relativeHlawka320Band1BoxCap560122_0.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560122_0) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/5000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(605086113/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560122_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1249649825769/1250000000000:ℚ),(141803/50000000:ℚ),(507741/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560122_2_valid : cap_relativeHlawka320Band1BoxCap560122_2.Valid (1041/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560122_2) (p:=(1041/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(605086113/5000000000000:ℚ)⟩,⟨(11538128891/10000000000000:ℚ),(11538128891/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560122 : ChartReplay 128 68 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2083d640n128 (by decide) (2083/1443:ℚ) 72915637473548334048710731805421155825171620546533921674552815301391039725062359302913196125489410295383763261259966110005101944842466356110268860353149212131761243116885148464578337468086666361764336157122932580096623065773247896535075361474520130033939988039792146384149262372030815201647272875352968490813692353627755024829896286783703456898158144014567366136077531794571867147767107223854780425178906897654237596166261227183130043828534848492897749235583466022155881267107042627142900339938966948830333801891071217558909441927552183301324899274457775207571388073881721844592496685219561009973128686575814339104513421929150670348816122939990085334127947197773652160259597740661189317852541178802562800364269831139698772808610001950916396654450830576538680954426559322183858351774399720495505897466093635739090168795358110054041607244538817686505494356473390283504763235965626113654031613425550424402676975790888184257103104417038125587376042672955616255242765491808099626828817068675841826839896125055768391870705876640288136922114477626895745569339031058804687818844801423776830306780855439717659840246658759849432650455845929265013019175157172467190428978453211679190739280195246786025892393588334983053026127331582292590248344322264658712400153900752186467398861044816704908931043867357051442078259018409311484119004295354217133577193615720698546113574371047659469717769196923243021881414206654939321304562595348850181427757828656999337111249497707315233534273649543950504852353915427868741680084994411963574851918910473308895702327378027586246963985720220454385056295305523658764231873845286133645244676176078948795525177951170888339589441580274017188975653087556553393979314754338290747216901765774708622437494102641311577818819237551791363481974269789 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560122_0,cap_relativeHlawka320Band1BoxCap560120_1,cap_relativeHlawka320Band1BoxCap560122_2,cap_relativeHlawka320Band1BoxCap560120_0,cap_relativeHlawka320Band1BoxCap560120_2,cap_relativeHlawka320Band1BoxCap560120_5,cap_relativeHlawka320Band1BoxCap560120_3,cap_relativeHlawka320Band1BoxCap560120_6,cap_relativeHlawka320Band1BoxCap560120_4,cap_relativeHlawka320Band1BoxCap560120_7,cap_relativeHlawka320Band1BoxCap560120_8,cap_relativeHlawka320Band1BoxCap560120_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560122_0 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3553337668913665157682782395595992427985294592466556709128623872967971898526065938552183632475099778294388553037907280950231405317941870104691067093021972693933670604123002079642838790074327849717890449311375481930914467391582846707035648397332611 (-2307724799024607776980107/563875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_1 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3553163779599783471253625876651656997351338855172053282692661515548005120376348326778132479351946583088608165088751309438114166512720562095691696327005905260244443404316828556820974208307411010366124308801673669638862929569582188777423412095049986 (-4615223829707898643519893/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_2 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3553330245538222569455717709034955924032453594345517393092496646723734844089354901281402294816224838792635587145282296897056104453635604630931391605654683279371742410156141556658378797268276344394293006718730897908198962368461146688843470534041858 (-4615439970935558928734349/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_3 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3548846344442219281644587942044428941344283151667756050222649098125769446984847067619365526881629247476530682195735708150409835076140865736446811505279599869888466882489994917407351937108158309082781556412203898628295260953600102657617400087666945 (-460961589181465372648293/112775000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_4 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3553270493877640236531929155033014080738255103526381795576190013608741606611282952296354937969495614162899421941585397629636243594070327391688650592836691297942991262600054782557927631770394483711238069554569701473208814889402582115826191878283521 (-4615362325001328559780107/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_5 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3552063218608249854194759951502883957992371089303818368695596258716639417026187138814201829355114476154470778968761167554184057998210086465536797879666345658715845855435968746196518997364436776572402896597512044479075102270138482636982416804528258 (-2306897087789774929030107/563875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_6 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3552999553697441713326504657805236018234029779003388053254593377706645282220437099157641653763967758920355532972532020410016002559401315029035756126897955934841001475053090096758057667562118469049109424709652234892903098346740303915583784753258759 (-4615010392751805750577821/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_7 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3552434126911079015087637774113480777818959037638980838231944530931431526781964910919996497437753999219257730668895524391571072030626021171145289853058230908441927498439832712800669802937394695100481577141178952256042552456161003819682552494895232 (-7382841668248693557/1804400000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_8 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3546353939625547996413730922209584065750228859805092749735503904566781858167246100633413281503503892986730797052432851216392944202740286584220284861651994717856461496469757570149158898544236155739361618196356538919394858573507687069159257462845568 (-460637846546711958894207/112775000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_9 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3551941006406222541130005002615598725692815031359064837637311738273702433239883223676209818940201062157777527535272953143704999721682890233363471089942547186700617663344412317686794571778002445393405494161633926097729233701839981432379358163918976 (-4613635432215675665061963/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_10 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3549139632889539832239392363049530605168292819104561884806266939535581260997344132611962574751368350198192422729733987490820505896521906890229216586848631908924473629723976626972923777016895366490810242576659917656525696528297166234673653851377792 (-4609996744198767494869893/1127750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560122_11 : ReplayLeaf 68 12 := (decodeReplayLeaf 16 3552724341820497371908503018846967160490975631206151009353764483032469302471305451828682578245305447498883242459552427149077368564424059802507950084549764195330111189180135615611281749984194320644776521137956533421642811969623275508543142797205771 (-4614652979484696119166753/1127750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560122 : ChartTree 68 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka320Band1BoxCap560122_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560122_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560122_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560122_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap560122_4))
          (.leaf leaf_relativeHlawka320Band1BoxCap560122_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560122_6))
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560122_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560122_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560122_9))
        (.leaf leaf_relativeHlawka320Band1BoxCap560122_10)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560122_11)

private def supportIndex_relativeHlawka320Band1BoxCap560122 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560122_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560122.support (supportIndex_relativeHlawka320Band1BoxCap560122 0 (by decide) j)).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560122_through68 : ∀ j : Fin 4, ((model_relativeHlawka320Band1BoxCap560122.support (supportIndex_relativeHlawka320Band1BoxCap560122 64 (by decide) j)).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560122 : ∀ j, ((model_relativeHlawka320Band1BoxCap560122.support j).witness).Valid supportGridRelative2083d640n128 (2083/1443:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560122 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560122_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560122 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560122_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560122_0_valid : leaf_relativeHlawka320Band1BoxCap560122_0.Valid model_relativeHlawka320Band1BoxCap560122 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560122_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_1_valid : leaf_relativeHlawka320Band1BoxCap560122_1.Valid model_relativeHlawka320Band1BoxCap560122 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560122_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_2_valid : leaf_relativeHlawka320Band1BoxCap560122_2.Valid model_relativeHlawka320Band1BoxCap560122 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560122_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_3_valid : leaf_relativeHlawka320Band1BoxCap560122_3.Valid model_relativeHlawka320Band1BoxCap560122 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560122_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_4_valid : leaf_relativeHlawka320Band1BoxCap560122_4.Valid model_relativeHlawka320Band1BoxCap560122 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560122_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_5_valid : leaf_relativeHlawka320Band1BoxCap560122_5.Valid model_relativeHlawka320Band1BoxCap560122 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560122_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_6_valid : leaf_relativeHlawka320Band1BoxCap560122_6.Valid model_relativeHlawka320Band1BoxCap560122 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560122_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_7_valid : leaf_relativeHlawka320Band1BoxCap560122_7.Valid model_relativeHlawka320Band1BoxCap560122 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560122_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_8_valid : leaf_relativeHlawka320Band1BoxCap560122_8.Valid model_relativeHlawka320Band1BoxCap560122 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560122_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_9_valid : leaf_relativeHlawka320Band1BoxCap560122_9.Valid model_relativeHlawka320Band1BoxCap560122 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560122_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_10_valid : leaf_relativeHlawka320Band1BoxCap560122_10.Valid model_relativeHlawka320Band1BoxCap560122 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560122_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560122_11_valid : leaf_relativeHlawka320Band1BoxCap560122_11.Valid model_relativeHlawka320Band1BoxCap560122 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560122) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560122_11 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560122 : tree_relativeHlawka320Band1BoxCap560122.Valid model_relativeHlawka320Band1BoxCap560122 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560122_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560122_1_valid,leaf_relativeHlawka320Band1BoxCap560122_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560122_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560122_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560122_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560122_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560122_7_valid,leaf_relativeHlawka320Band1BoxCap560122_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560122_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560122_10_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560122_11_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560122 (p : ℝ) (hpa : (1041/320 : ℝ)≤p) (hpb : p≤(2083/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560122.orders model_relativeHlawka320Band1BoxCap560122.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560122,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560122.orders model_relativeHlawka320Band1BoxCap560122.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560122.orders model_relativeHlawka320Band1BoxCap560122.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560122.caps j).Valid (1041/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560122_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560122_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560120_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560122.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560122.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560122,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560122.signs i (model_relativeHlawka320Band1BoxCap560122.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560122 p (1041/320 : ℝ) (2083/640:ℚ) (2083/1443:ℚ) supportGridRelative2083d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2083d640n128,support_relativeHlawka320Band1BoxCap560122,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560122 valid_relativeHlawka320Band1BoxCap560122
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1041/320 : ℝ)≤p) (hb : p≤(2083/640 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1599753767/1353300000 : ℝ) (510469613/225550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560120 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560121 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560122 p ha hb X h he ht

#print axioms solution
