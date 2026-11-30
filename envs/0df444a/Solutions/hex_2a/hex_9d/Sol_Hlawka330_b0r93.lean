-- Prove2me | solution 1 for Hlawka330.b0r93
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:56:15.455457+00:00
-- url     : https://prove2.me/submissions/29ea27d0-f91c-4ceb-993b-048eaf7ea13c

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

def gridExponentsRelative107d32n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111643820714, 10111643820717), (10223657516902, 10223657516905), (10336039454606, 10336039454609),
  (10448788019524, 10448788019527), (10561901616627, 10561901616630), (10675378669788, 10675378669791), (10789217621412, 10789217621415),
  (10903416932089, 10903416932092), (11017975080245, 11017975080248), (11132890561808, 11132890561811), (11248161889880, 11248161889883),
  (11363787594422, 11363787594425), (11479766221939, 11479766221942), (11596096335179, 11596096335182), (11712776512841, 11712776512844),
  (11829805349284, 11829805349287), (11947181454248, 11947181454251), (12064903452582, 12064903452585), (12182969983976, 12182969983979),
  (12301379702698, 12301379702701), (12420131277346, 12420131277349), (12539223390597, 12539223390600), (12658654738963, 12658654738966),
  (12778424032560, 12778424032563), (12898529994872, 12898529994875), (13018971362529, 13018971362532), (13139746885088, 13139746885091),
  (13260855324815, 13260855324818), (13382295456476, 13382295456479), (13504066067133, 13504066067136), (13626165955944, 13626165955947),
  (13748593933962, 13748593933965), (13871348823952, 13871348823955), (13994429460196, 13994429460199), (14117834688313, 14117834688316),
  (14241563365078, 14241563365081), (14365614358251, 14365614358254), (14489986546399, 14489986546402), (14614678818735, 14614678818738),
  (14739690074949, 14739690074952), (14865019225048, 14865019225051), (14990665189201, 14990665189204), (15116626897581, 15116626897584),
  (15242903290221, 15242903290224), (15369493316858, 15369493316861), (15496395936794, 15496395936797), (15623610118753, 15623610118756),
  (15751134840742, 15751134840745), (15878969089916, 15878969089919), (16007111862442, 16007111862445), (16135562163372, 16135562163375),
  (16264319006514, 16264319006517), (16393381414306, 16393381414309), (16522748417694, 16522748417697), (16652419056011, 16652419056014),
  (16782392376858, 16782392376861), (16912667435991, 16912667435994), (17043243297203, 17043243297206), (17174119032220, 17174119032223),
  (17305293720582, 17305293720585), (17436766449544, 17436766449547), (17568536313968, 17568536313971), (17700602416218, 17700602416221),
  (17832963866061, 17832963866064), (17965619780569, 17965619780572), (18098569284018, 18098569284021), (18231811507793, 18231811507796),
  (18365345590298, 18365345590301), (18499170676858, 18499170676861), (18633285919633, 18633285919636), (18767690477527, 18767690477530),
  (18902383516101, 18902383516104), (19037364207488, 19037364207491), (19172631730306, 19172631730309), (19308185269580, 19308185269583),
  (19444024016657, 19444024016660), (19580147169128, 19580147169131), (19716553930746, 19716553930749), (19853243511356, 19853243511359),
  (19990215126812, 19990215126815), (20127467998906, 20127467998909), (20265001355296, 20265001355299), (20402814429429, 20402814429432),
  (20540906460478, 20540906460481), (20679276693264, 20679276693267), (20817924378195, 20817924378198), (20956848771194, 20956848771197),
  (21096049133634, 21096049133637), (21235524732276, 21235524732279), (21375274839200, 21375274839203), (21515298731745, 21515298731748),
  (21655595692448, 21655595692451), (21796165008982, 21796165008985), (21937005974094, 21937005974097), (22078117885551, 22078117885554),
  (22219500046078, 22219500046081), (22361151763302, 22361151763305), (22503072349696, 22503072349699), (22645261122524, 22645261122527),
  (22787717403788, 22787717403791), (22930440520171, 22930440520174), (23073429802988, 23073429802991), (23216684588130, 23216684588133),
  (23360204216019, 23360204216022), (23503988031552, 23503988031555), (23648035384053, 23648035384056), (23792345627226, 23792345627229),
  (23936918119106, 23936918119109), (24081752222012, 24081752222015), (24226847302500, 24226847302503), (24372202731316, 24372202731319),
  (24517817883353, 24517817883356), (24663692137606, 24663692137609), (24809824877128, 24809824877131), (24956215488985, 24956215488988),
  (25102863364217, 25102863364220), (25249767897792, 25249767897795), (25396928488569, 25396928488572), (25544344539253, 25544344539256),
  (25692015456359, 25692015456362), (25839940650168, 25839940650171), (25988119534693, 25988119534696), (26136551527637, 26136551527640),
  (26285236050354, 26285236050357), (26434172527817, 26434172527820), (26583360388577, 26583360388580), (26732799064727, 26732799064730),
  (26882487991867, 26882487991870)
]

def supportGridRelative107d32n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative107d32n128[i.val]!⟩

theorem supportGridValidRelative107d32n128 : supportGridRelative107d32n128.Valid (107/75:ℚ) (107/75:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1069/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (144116088877/625000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1588035548403/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (769116088877/625000000000 : ℝ) ^ (1069/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(769116088877/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(1069/320:ℚ)) ⟨769116088877, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2778778594087/2000000000000 : ℝ) ^ (1069/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2778778594087/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1069/320:ℚ)) ⟨2778778594087, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1069/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1426956967/1175900000:ℚ),(5165314377/2351800000:ℚ),(22401/31250:ℚ),(144116088877/625000000000:ℚ),(1588035548403/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0930_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000219/2500000000000:ℚ),(22737/50000000:ℚ),(230267/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_0_valid : cap_relativeHlawka330Band0Box0930_0.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_0) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(189896377/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(189896377/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(230267/100000000:ℚ),(230267/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_1_valid : cap_relativeHlawka330Band0Box0930_1.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_1) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499422524621/2500000000000:ℚ),(415059/100000000:ℚ),(230251/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_2_valid : cap_relativeHlawka330Band0Box0930_2.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_2) (p:=(1069/320:ℚ)) (caps:=![⟨(189896377/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(189896377/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623542942671/625000000000:ℚ),(7191/3125000:ℚ),(20953/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_3_valid : cap_relativeHlawka330Band0Box0930_3.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_3) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623542942671/625000000000:ℚ),(20953/1000000:ℚ),(7191/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_4_valid : cap_relativeHlawka330Band0Box0930_4.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_4) (p:=(1069/320:ℚ)) (caps:=![⟨(1923733943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000037/156250000000:ℚ),(230267/100000000:ℚ),(1162783/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_5_valid : cap_relativeHlawka330Band0Box0930_5.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_5) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156250000037/156250000000:ℚ),(1162783/100000000:ℚ),(230267/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_6_valid : cap_relativeHlawka330Band0Box0930_6.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_6) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623542942671/625000000000:ℚ),(20953/1000000:ℚ),(290501/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_7_valid : cap_relativeHlawka330Band0Box0930_7.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_7) (p:=(1069/320:ℚ)) (caps:=![⟨(1923733943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1923733943/2000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623542942671/625000000000:ℚ),(290501/25000000:ℚ),(20953/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_8_valid : cap_relativeHlawka330Band0Box0930_8.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_8) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1923733943/2000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0930_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000037/156250000000:ℚ),(1162783/100000000:ℚ),(1162783/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0930_9_valid : cap_relativeHlawka330Band0Box0930_9.Valid (1069/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0930_9) (p:=(1069/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(48720680521/5000000000000:ℚ),(48720680521/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0930 : ChartReplay 128 65 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative107d32n128 (by decide) (107/75:ℚ) 319594632800408843043303214411587500704010762334057227205803552096579988155838938017685248883289607744765850291447247315687097020342616048382350650561991231211076421302663863402696960112331318377035925230068642240044853348291572631441664810196103714309030075102721837713846118135453243021438983849435847513271491641893888969969475659191446911910429480884559010358942515195279125406190593459254327332575256051008479692905097749639514027034278468926523857152319385046798481614354722234632632832197171084924850861782827518798210343257578643121410530728973660433375487626235771391292374414665420354745249458077009390786197456103384040944322079664219065888949850524475418252183424782348831555816338194509817931585654663821930287963492243119526979356957597825009546663913915458424577492010634747472978603773515483348136752250970076741000185872627018513184071011134036499141609082685932459802877460937673321966314605917313198787668124258673215301883764589679963150225716002783473185322343032600730338719741601946461478464207922865898015577576125383820267383119398058005791668713859642816995644959482519444310432259893526441109024347630583542926309732012234160821883821871652268131117979819481343529297426423156506878738392070533982982130277304524124103891409394565654260280999842614757550880193462723488309595536748125742280675520905910626949924491592063555095252819456516391540735986130529058634192419120452397846007756186030411830512249094902378849669466585609564899442453382611410077431711177017834218877555106602006098493110992080063857692301837411675455571168203538443278753467998626065177914430822630816727015603278498169920360147591656388704497229235893960332342753678194331538604124 j.val
  caps := ![cap_relativeHlawka330Band0Box0930_0,cap_relativeHlawka330Band0Box0930_1,cap_relativeHlawka330Band0Box0930_2,cap_relativeHlawka330Band0Box0930_3,cap_relativeHlawka330Band0Box0930_4,cap_relativeHlawka330Band0Box0930_5,cap_relativeHlawka330Band0Box0930_6,cap_relativeHlawka330Band0Box0930_7,cap_relativeHlawka330Band0Box0930_8,cap_relativeHlawka330Band0Box0930_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0930_0 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3716834387410770820050523117962723998507550867622925027169301355061993700161015426456258028616102931156538198831424344068097491651209598500539688807021256625291498650668274236962169307504033392237599234353932382853561084067664458365940181058539649 (-503394305516925651183/117590000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_1 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3716661071129378581432623124086380168733266351083233133723726861316869370774847815439863331361728998424515783006678807274395981396847108101787445823357154864058252594573320388157617127932539066459499407580579139424584440354959480577645972212109570 (-6292135449173360479799151/1469875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_2 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3716886194757282732289265397270843208057906403993000168995904095253509503615690614119298965578873151472324046474535531911272934751564062763992696178405801708298233689037649003213379639508514996133307075956930351175889244653239033884448395740008706 (-25170066518471796323653827/5879500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_3 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3713494649869428032136541360474256824951771337675709545379867200454018548141152861935431070750422005133607364100404262964212080837584598791149004839160934866436869768595146127633260590495402957570502729845961171312316743578967859517316249191403777 (-1571693693769648112603701/367468750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_4 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3716811882862059909097764454125844369085586075339909407216370454380678952545815319829555908559064112187742941387941019671905486317433266307506862818445463291983957742533758786961760193652904580021214233622524053932144619471007313740817325801820417 (-25169562898329650871171039/5879500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_5 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3715546496888764387293872068999236371125025717137489279571530020820886166817840122429081488414243488079653352899474621137104437301997745136569300377870021242169888985970009195129765836125065439059189214958435604042179997205889259016506946528907394 (-786281061897135296702481/183734375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_6 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3716764216977637422293686902968487327707121499777069604609652678625593981671027273281261442758300930032159061243739208809097166693941986415760454603460246515550161863197690976901455010225414033529625465918222960050924982068426062776031428630237445 (-1573077551541468104062527/367468750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_7 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3715290325318657459924409062592584766358260101865810767693660125118446213241450360499081685843817979076891868457708492380543788878670910911394809629862758054791828383900571003673316494363080976319237650499265745182979374393231421667693484319133957 (-503185189146857342073/117590000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_8 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3715925505787251488587839914506591760961457542242014595200216271542962959894431884293206149368486268120962474313017807364663138282437490813529693585567586469221781702596810277329376184829273872523024292736513595735236495380714232750093972181106816 (-5032712125238816051658243/1175900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_9 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3709133377726353428216435848408603143508906955093304877739772810864405318777037618286174306071785709988877837235656716834853066080583428430779651454715315170445659487028625004074312782733513425619723930756597303554431011042754525831830847070257280 (-25117565529195737522599569/5879500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_10 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3715136440048073284978072631405105291425195836192168942676310368306870306052069498137197799402215915497987095290864166755723746482547729642828291426519765478961589088185589264765537624598953458948364722066994316755810444414698147831746478665773184 (-786194303464735589290269/183734375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_11 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3712291620249851878072096353715133198183238766988726970388066598126969023287611754436670804889259473591517817955095230322827702473730593525122127589801303530319252929122860374642646814424481790564475906901218126679606205945293899312167623439827072 (-98199032448479357165589/22966796875000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0930_12 : ReplayLeaf 65 10 := (decodeReplayLeaf 16 3714968176871368917749800719839030115484060203882543965668935288072509781990479680222273813304107484536483513060945212787963853517133283854475300158061694642453924392845570418611133552536001608675276673707629529119615377943347146971129739873046656 (-1572317350428974243985663/367468750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0930 : ChartTree 65 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0930_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0930_1)
                  (.leaf leaf_relativeHlawka330Band0Box0930_2)))
              (.leaf leaf_relativeHlawka330Band0Box0930_3))
            (.leaf leaf_relativeHlawka330Band0Box0930_4))
          (.leaf leaf_relativeHlawka330Band0Box0930_5))
        (.leaf leaf_relativeHlawka330Band0Box0930_6))
      (.leaf leaf_relativeHlawka330Band0Box0930_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0930_8)
            (.leaf leaf_relativeHlawka330Band0Box0930_9))
          (.leaf leaf_relativeHlawka330Band0Box0930_10))
        (.leaf leaf_relativeHlawka330Band0Box0930_11))
      (.leaf leaf_relativeHlawka330Band0Box0930_12))

private def supportIndex_relativeHlawka330Band0Box0930 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0930_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0930.support (supportIndex_relativeHlawka330Band0Box0930 0 (by decide) j)).witness).Valid supportGridRelative107d32n128 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0930_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band0Box0930.support (supportIndex_relativeHlawka330Band0Box0930 64 (by decide) j)).witness).Valid supportGridRelative107d32n128 (107/75:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0930 : ∀ j, ((model_relativeHlawka330Band0Box0930.support j).witness).Valid supportGridRelative107d32n128 (107/75:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0930 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0930_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0930 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0930_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0930_0_valid : leaf_relativeHlawka330Band0Box0930_0.Valid model_relativeHlawka330Band0Box0930 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0930_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_1_valid : leaf_relativeHlawka330Band0Box0930_1.Valid model_relativeHlawka330Band0Box0930 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0930_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_2_valid : leaf_relativeHlawka330Band0Box0930_2.Valid model_relativeHlawka330Band0Box0930 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0930_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_3_valid : leaf_relativeHlawka330Band0Box0930_3.Valid model_relativeHlawka330Band0Box0930 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0930_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_4_valid : leaf_relativeHlawka330Band0Box0930_4.Valid model_relativeHlawka330Band0Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0930_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_5_valid : leaf_relativeHlawka330Band0Box0930_5.Valid model_relativeHlawka330Band0Box0930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0930_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_6_valid : leaf_relativeHlawka330Band0Box0930_6.Valid model_relativeHlawka330Band0Box0930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0930_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_7_valid : leaf_relativeHlawka330Band0Box0930_7.Valid model_relativeHlawka330Band0Box0930 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0930_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_8_valid : leaf_relativeHlawka330Band0Box0930_8.Valid model_relativeHlawka330Band0Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0930_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_9_valid : leaf_relativeHlawka330Band0Box0930_9.Valid model_relativeHlawka330Band0Box0930 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0930_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_10_valid : leaf_relativeHlawka330Band0Box0930_10.Valid model_relativeHlawka330Band0Box0930 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0930_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_11_valid : leaf_relativeHlawka330Band0Box0930_11.Valid model_relativeHlawka330Band0Box0930 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0930_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0930_12_valid : leaf_relativeHlawka330Band0Box0930_12.Valid model_relativeHlawka330Band0Box0930 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0930) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0930_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0930 : tree_relativeHlawka330Band0Box0930.Valid model_relativeHlawka330Band0Box0930 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0930_0_valid,⟨leaf_relativeHlawka330Band0Box0930_1_valid,leaf_relativeHlawka330Band0Box0930_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0930_3_valid⟩,leaf_relativeHlawka330Band0Box0930_4_valid⟩,leaf_relativeHlawka330Band0Box0930_5_valid⟩,leaf_relativeHlawka330Band0Box0930_6_valid⟩,leaf_relativeHlawka330Band0Box0930_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0930_8_valid,leaf_relativeHlawka330Band0Box0930_9_valid⟩,leaf_relativeHlawka330Band0Box0930_10_valid⟩,leaf_relativeHlawka330Band0Box0930_11_valid⟩,leaf_relativeHlawka330Band0Box0930_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0930 (p : ℝ) (hpa : (1069/320 : ℝ)≤p) (hpb : p≤(107/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1426956967/1175900000 : ℝ) (5165314377/2351800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0930.orders model_relativeHlawka330Band0Box0930.signs := by
    simpa only [model_relativeHlawka330Band0Box0930,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0930.orders model_relativeHlawka330Band0Box0930.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0930.orders model_relativeHlawka330Band0Box0930.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0930.caps j).Valid (1069/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0930_0_valid
    · exact cap_relativeHlawka330Band0Box0930_1_valid
    · exact cap_relativeHlawka330Band0Box0930_2_valid
    · exact cap_relativeHlawka330Band0Box0930_3_valid
    · exact cap_relativeHlawka330Band0Box0930_4_valid
    · exact cap_relativeHlawka330Band0Box0930_5_valid
    · exact cap_relativeHlawka330Band0Box0930_6_valid
    · exact cap_relativeHlawka330Band0Box0930_7_valid
    · exact cap_relativeHlawka330Band0Box0930_8_valid
    · exact cap_relativeHlawka330Band0Box0930_9_valid
  have hExtra : model_relativeHlawka330Band0Box0930.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0930.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0930,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0930.signs i (model_relativeHlawka330Band0Box0930.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0930 p (1069/320 : ℝ) (107/32:ℚ) (107/75:ℚ) supportGridRelative107d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative107d32n128,support_relativeHlawka330Band0Box0930,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0930 valid_relativeHlawka330Band0Box0930
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1069/320 : ℝ)≤p) (hb : p≤(107/32 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1426956967/1175900000 : ℝ) (5165314377/2351800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0930 p ha hb X h he ht

#print axioms solution
