-- Prove2me | solution 1 for Hlawka320.b0r56p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:52:08.836318+00:00
-- url     : https://prove2.me/submissions/0956222f-26e0-47e4-aa1f-3c485806f626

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

def gridExponentsRelative257d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113635724457, 10113635724460), (10227670295896, 10227670295899), (10342102029993, 10342102029996),
  (10456929262366, 10456929262369), (10572150348183, 10572150348186), (10687763661790, 10687763661793), (10803767596348, 10803767596351),
  (10920160563473, 10920160563476), (11036940992892, 11036940992895), (11154107332103, 11154107332106), (11271658046052, 11271658046055),
  (11389591616807, 11389591616810), (11507906543246, 11507906543249), (11626601340758, 11626601340761), (11745674540941, 11745674540944),
  (11865124691313, 11865124691316), (11984950355036, 11984950355039), (12105150110631, 12105150110634), (12225722551717, 12225722551720),
  (12346666286746, 12346666286749), (12467979938748, 12467979938751), (12589662145081, 12589662145084), (12711711557186, 12711711557189),
  (12834126840351, 12834126840354), (12956906673479, 12956906673482), (13080049748858, 13080049748861), (13203554771941, 13203554771944),
  (13327420461130, 13327420461133), (13451645547562, 13451645547565), (13576228774905, 13576228774908), (13701168899153, 13701168899156),
  (13826464688428, 13826464688431), (13952114922790, 13952114922793), (14078118394044, 14078118394047), (14204473905556, 14204473905559),
  (14331180272075, 14331180272078), (14458236319551, 14458236319554), (14585640884965, 14585640884968), (14713392816159, 14713392816162),
  (14841490971669, 14841490971672), (14969934220563, 14969934220566), (15098721442285, 15098721442288), (15227851526492, 15227851526495),
  (15357323372911, 15357323372914), (15487135891181, 15487135891184), (15617288000712, 15617288000715), (15747778630541, 15747778630544),
  (15878606719191, 15878606719194), (16009771214532, 16009771214535), (16141271073649, 16141271073652), (16273105262707, 16273105262710),
  (16405272756826, 16405272756829), (16537772539950, 16537772539953), (16670603604723, 16670603604726), (16803764952368, 16803764952371),
  (16937255592570, 16937255592573), (17071074543352, 17071074543355), (17205220830968, 17205220830971), (17339693489784, 17339693489787),
  (17474491562169, 17474491562172), (17609614098388, 17609614098391), (17745060156495, 17745060156498), (17880828802226, 17880828802229),
  (18016919108899, 18016919108902), (18153330157313, 18153330157316), (18290061035648, 18290061035651), (18427110839367, 18427110839370),
  (18564478671125, 18564478671128), (18702163640670, 18702163640673), (18840164864756, 18840164864759), (18978481467048, 18978481467051),
  (19117112578037, 19117112578040), (19256057334953, 19256057334956), (19395314881677, 19395314881680), (19534884368658, 19534884368661),
  (19674764952832, 19674764952835), (19814955797537, 19814955797540), (19955456072440, 19955456072443), (20096264953452, 20096264953455),
  (20237381622652, 20237381622655), (20378805268218, 20378805268221), (20520535084343, 20520535084346), (20662570271169, 20662570271172),
  (20804910034711, 20804910034714), (20947553586788, 20947553586791), (21090500144957, 21090500144960), (21233748932435, 21233748932438),
  (21377299178043, 21377299178046), (21521150116132, 21521150116135), (21665300986521, 21665300986524), (21809751034435, 21809751034438),
  (21954499510436, 21954499510439), (22099545670368, 22099545670371), (22244888775291, 22244888775294), (22390528091424, 22390528091427),
  (22536462890085, 22536462890088), (22682692447632, 22682692447635), (22829216045408, 22829216045411), (22976032969683, 22976032969686),
  (23123142511599, 23123142511602), (23270543967116, 23270543967119), (23418236636958, 23418236636961), (23566219826559, 23566219826562),
  (23714492846013, 23714492846016), (23863055010024, 23863055010027), (24011905637850, 24011905637853), (24161044053259, 24161044053262),
  (24310469584477, 24310469584480), (24460181564141, 24460181564144), (24610179329252, 24610179329255), (24760462221125, 24760462221128),
  (24911029585349, 24911029585352), (25061880771736, 25061880771739), (25213015134277, 25213015134280), (25364432031103, 25364432031106),
  (25516130824434, 25516130824437), (25668110880542, 25668110880545), (25820371569707, 25820371569710), (25972912266175, 25972912266178),
  (26125732348118, 26125732348121), (26278831197591, 26278831197594), (26432208200497, 26432208200500), (26585862746543, 26585862746546),
  (26739794229205, 26739794229208), (26894002045687, 26894002045690), (27048485596884, 27048485596887), (27203244287348, 27203244287351),
  (27358277525247, 27358277525250)
]

def supportGridRelative257d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative257d80n128[i.val]!⟩

theorem supportGridValidRelative257d80n128 : supportGridRelative257d80n128.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (411/128 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (602354646783/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (835126219357/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3102354646783/2500000000000 : ℝ) ^ (411/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3102354646783/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(411/128:ℚ)) ⟨3102354646783, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7039835512923/5000000000000 : ℝ) ^ (411/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7039835512923/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(411/128:ℚ)) ⟨7039835512923, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (411/128 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7992937/6850000:ℚ),(19703743/8562500:ℚ),(709413/1000000:ℚ),(602354646783/2500000000000:ℚ),(835126219357/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560360_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(33891/50000000:ℚ),(313693/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_0_valid : cap_relativeHlawka320Band0BoxCap560360_0.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_0) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(68016769/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(68016769/500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(313693/100000000:ℚ),(313693/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_1_valid : cap_relativeHlawka320Band0BoxCap560360_1.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_1) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996926122173/10000000000000:ℚ),(559603/100000000:ℚ),(313663/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_2_valid : cap_relativeHlawka320Band0BoxCap560360_2.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_2) (p:=(411/128:ℚ)) (caps:=![⟨(68016769/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(68016769/500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1249615765127/1250000000000:ℚ),(559603/100000000:ℚ),(1059/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_3_valid : cap_relativeHlawka320Band0BoxCap560360_3.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_3) (p:=(411/128:ℚ)) (caps:=![⟨(68016769/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(68016769/500000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(68016769/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9993852847173/10000000000000:ℚ),(559551/100000000:ℚ),(559551/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_4_valid : cap_relativeHlawka320Band0BoxCap560360_4.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_4) (p:=(411/128:ℚ)) (caps:=![⟨(68016769/500000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(68016769/500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985831717191/5000000000000:ℚ),(313421/100000000:ℚ),(1290309/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_5_valid : cap_relativeHlawka320Band0BoxCap560360_5.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_5) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(116633416273/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006591/10000000000000:ℚ),(313693/100000000:ℚ),(289431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_6_valid : cap_relativeHlawka320Band0BoxCap560360_6.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_6) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(116633416273/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4985831717191/5000000000000:ℚ),(1290309/50000000:ℚ),(313421/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_7_valid : cap_relativeHlawka320Band0BoxCap560360_7.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_7) (p:=(411/128:ℚ)) (caps:=![⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006591/10000000000000:ℚ),(289431/20000000:ℚ),(313693/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_8_valid : cap_relativeHlawka320Band0BoxCap560360_8.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_8) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2492915858379/2500000000000:ℚ),(1290309/50000000:ℚ),(1445909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_9_valid : cap_relativeHlawka320Band0BoxCap560360_9.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_9) (p:=(411/128:ℚ)) (caps:=![⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(116633416273/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006591/10000000000000:ℚ),(289431/20000000:ℚ),(289431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_10_valid : cap_relativeHlawka320Band0BoxCap560360_10.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_10) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560360_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492915858379/2500000000000:ℚ),(1445909/100000000:ℚ),(1290309/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560360_11_valid : cap_relativeHlawka320Band0BoxCap560360_11.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560360_11) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(116633416273/10000000000000:ℚ),(116633416273/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560360 : ChartReplay 128 101 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 32446543437045526780958781489632638861151446518015523714182178736464683835744574074934064617798807372452669223213749374489640431594368548381796185121522753179755782538874819717963968983237460335572461308509727396645788792126006154516152366223869198094603670401951328844979027105680342545379210766658671358449217836515184285554042397759900420477056096124888468783976062890174922133597993734323082376127966757687318120332362733195026647668002314057445863955216045771512562654111597953431948335559219334631508735325626339198841681795134494921812326975337070079804162425179371752572203839449038189481506992307798072159010835123131372098008041410532180202288118225835562333357048277645670479065763516470175760745469391662600814588049562367804784407279960114922732511896123975240562513681638420874741280266473546773996673636738734821784529173290292245468962198832409406224320681741250261628198805185636406688851471736562623179680634284678402066619118791456846310953310973467424599703218040470317275417333606906188876560746107736999198753644754489672560408825521306551511079475492064824827073337143753043250991984604228954308149839919172952344761460976760619185343909872781092633852690890650964591048856476151569500641544023735875485963266078734684002118410748294712096591249141855417141077875885502381690193026935291696876940940118473214275462289690645176736965191205840198815442941665290685822375903173387875751329618647942804651891556380958294448746433540250809465963040115730139229028686418831909202609436326619007789448974916848949187585069049111283000773360507700988124341357028363271498274953209505936201722350939865892579766386296618094415802563456190055516412008619846725330635350662018570013963084010637020913284492691306056799458993312468223105567807056155302673513780429717033603687970092403496358330172339665406090943061123704921359610534699576843775276489104316636344231226647969332237904391165880773886645012100969953650013960282148375873498311637082747735733729336325572011954588442017235899793973318249832123764144737953746170093821134471210965723143428034570823282282038007658216756223194751990032928558080909046784510193096995733943464319205306471819753793247401988113234279793204036626811944647270155568341322146683356722924267360306261155333200450500995136890649706062289074484775671688814309339641207872346993678539070501019947777740196289513597030706960472266750833566052538059867072978858025399597032364704892725321395952143650386349036395612788355066197582394977156522509917800177741213864139131787263553206759487413360787922459916636415776434371890940406080613567266875523966035322615844482088432 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560360_0,cap_relativeHlawka320Band0BoxCap560360_1,cap_relativeHlawka320Band0BoxCap560360_2,cap_relativeHlawka320Band0BoxCap560360_3,cap_relativeHlawka320Band0BoxCap560360_4,cap_relativeHlawka320Band0BoxCap560360_5,cap_relativeHlawka320Band0BoxCap560360_6,cap_relativeHlawka320Band0BoxCap560360_7,cap_relativeHlawka320Band0BoxCap560360_8,cap_relativeHlawka320Band0BoxCap560360_9,cap_relativeHlawka320Band0BoxCap560360_10,cap_relativeHlawka320Band0BoxCap560360_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560360_0 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473742700646428354131045347085787060956508394158759030112854631945655538259777884595645811316358948477366587464370643274127177878330845736606696910082104012696161708226094816237618406399010107724282776855543043050883207940464416826946573346316417 (-68516146645355801416599/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_1 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473771013660836691966147753447316359288979541943602692901662046158907033415617205426668605767499383843671836366011484068645835583611255482142990636675881332934308928274387095345431088169312797859638549700263730986202582078018947939442721782280321 (-2740668221284206770271/685000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_2 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473819617234788730977025453598158968288582037123149076558048565402269639900122636607227817562912483495523195775226968006258075861680766140894180110038635278539187875539342185243848254687102205164995743210781672709418170558473426193547911895826690 (-34258831872623631505533/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_3 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473599129960670312965777814544069473227253675330747853129820704603277511771381866593755665954017056447811206128551919451327146626656786409167611777114628644343075137640921400241947891683298939229295041952479321539643599991067341463518402610270339 (-17128328887963651275669/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_4 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473791955393664602638826168362694904437452486424629742613477059023551157371083857845752137265776902904377879342505310836308554856122786359815158427167930299339872954277684997737807746605783805625100450114973693823888093115331062321541946164232452 (-68517117549821998480533/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_5 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473627755538255118987843113128340977120192663925772252597577370786594434272171137663862769186162324031262868362729097519058938815714991076495863208461740012633231674153569770681818490773220923897631356415335066103363027944297622339457123494555779 (-6851387941174300924527/1712500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_6 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473797190826871814458302367804016576100718443651006173943856841971138934134265298173881281424163399321957124588452750504679042998310917441238438114715566685787457934786000642911157614670368840793594383261606845456386372708741892131109270082666756 (-68517220849404793184451/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_7 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473657735556271257259933081037326560453029512960155284256776462148376755389017388583460648584982519877924851376626901672054952442697698051832636554022704918314066906271424840703416326528265243106286695741267035854644221550216594432057227036921987 (-68514470381382742002237/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_8 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473884031296087693732778997726561168225054790854460974012042850579716093408603458504414315371952733735717637461771945394102456590474660360567954898633795800885969784552458483448236622105319495440732593259416531510873545136106275864530241545945348 (-68518934197497671983209/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_9 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3469703316481328253231656078257274865139124229004660267592929514096296160768589510971049217220424675083060644415101306227157056769851167529982309796201460428353188463591726055036092268674025137869299630012848400028772938480849359983601177637536001 (-17109118563604788952293/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_10 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3468039204082491754991341555817409133312509137881935611728727502770905444988832846819305588007750665157209198681995809634539903533214925820787323684312594427451452316851169377189216992270567612389606293382910013130780978901738842923220855317709057 (-34201825451711881754571/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_11 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473253070430375767560811691797478826406785142343064754877334651787825045710810247541791757319597066332532667676262745560629566308498859589114139356237947440213044183280588863793464531725283089481787048514237189319482886856952553160828781880983680 (-68506489934989745441109/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_12 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3467634200346488199123659439792731696915756352510869790314441680583059514901191213683253166719855038081789511170707432557970363066666335342559038995884099076275089497011536729122111184712344358397123181754392737529983543155633038843412531751010567 (-34197831394063837736553/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_13 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473690398408219778583378016807863705490905390163465061496187896879772535831145512601833937888886651529021792476781766764241546555191056237468058692972383381226520946318575086123173151993002613820249536582232996659993508372802711244356337572364552 (-68515115728122013787031/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_14 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3473175268246348732288799967544134502636321313270307295703415482888396173482484258906291684771174921132740808203146948976259106536751194509549708882015311474323225184529001491915719527622735531305736362007676947953208168260079189227906423309582600 (-8563119435745802035191/2140625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_15 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3472880390936213681391337800588322025377900285472165024752656697961377083123155627832395028015587057106138279998634215170502627090909121169770547978047803592447634895403053365564812320508463140196590994167369487936636590393328687277737489211576450 (-13699827757695863439801/3425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_16 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3467440333036238626074648555552413644124090467490612979865633616382060526389963501879893431758339521221537980715121788167823846358957473384515932952198111118969451659397671928475887603479660731025980065094214900067787479281514163784131635937382530 (-68391838124899211635137/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_17 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3467993569858716402547365998549839919000252756621476149771649344865095928398334866464990996937036649460987350340528125384364837376375728790426806407303436050100688845562972872942148605715633355201061882867021459364442099588247388760604368002252930 (-17100687803523422487639/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560360_18 : ReplayLeaf 101 12 := (decodeReplayLeaf 16 3469668726156457788516738720985922363225120717104266689242588182687236395493383082143442929733705008291700972338831626360369494400273175262667020863716968133059255116255154769781137484767253780867568911357818813598908053752309375149099688502210690 (-4277236975290951328533/1070312500000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560360 : ChartTree 101 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560360_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560360_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560360_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560360_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560360_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560360_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560360_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560360_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560360_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560360_14))
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560360_15)
          (.leaf leaf_relativeHlawka320Band0BoxCap560360_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560360_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560360_18))

private def supportIndex_relativeHlawka320Band0BoxCap560360 {n : ℕ} (start : ℕ) (h : start+n≤101)
    (j : Fin n) : Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560360_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560360.support (supportIndex_relativeHlawka320Band0BoxCap560360 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560360_through101 : ∀ j : Fin 37, ((model_relativeHlawka320Band0BoxCap560360.support (supportIndex_relativeHlawka320Band0BoxCap560360 64 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560360 : ∀ j, ((model_relativeHlawka320Band0BoxCap560360.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560360 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560360_through64 a
    rwa [hEq] at hValid
  by_cases ht101 : j.val<101
  · let a : Fin 37 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560360 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560360_through101 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560360_0_valid : leaf_relativeHlawka320Band0BoxCap560360_0.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560360_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_1_valid : leaf_relativeHlawka320Band0BoxCap560360_1.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560360_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_2_valid : leaf_relativeHlawka320Band0BoxCap560360_2.Valid model_relativeHlawka320Band0BoxCap560360 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560360_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_3_valid : leaf_relativeHlawka320Band0BoxCap560360_3.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560360_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_4_valid : leaf_relativeHlawka320Band0BoxCap560360_4.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560360_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_5_valid : leaf_relativeHlawka320Band0BoxCap560360_5.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560360_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_6_valid : leaf_relativeHlawka320Band0BoxCap560360_6.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560360_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_7_valid : leaf_relativeHlawka320Band0BoxCap560360_7.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560360_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_8_valid : leaf_relativeHlawka320Band0BoxCap560360_8.Valid model_relativeHlawka320Band0BoxCap560360 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560360_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_9_valid : leaf_relativeHlawka320Band0BoxCap560360_9.Valid model_relativeHlawka320Band0BoxCap560360 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560360_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_10_valid : leaf_relativeHlawka320Band0BoxCap560360_10.Valid model_relativeHlawka320Band0BoxCap560360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560360_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_11_valid : leaf_relativeHlawka320Band0BoxCap560360_11.Valid model_relativeHlawka320Band0BoxCap560360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560360_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_12_valid : leaf_relativeHlawka320Band0BoxCap560360_12.Valid model_relativeHlawka320Band0BoxCap560360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560360_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_13_valid : leaf_relativeHlawka320Band0BoxCap560360_13.Valid model_relativeHlawka320Band0BoxCap560360 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560360_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_14_valid : leaf_relativeHlawka320Band0BoxCap560360_14.Valid model_relativeHlawka320Band0BoxCap560360 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560360_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_15_valid : leaf_relativeHlawka320Band0BoxCap560360_15.Valid model_relativeHlawka320Band0BoxCap560360 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560360_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_16_valid : leaf_relativeHlawka320Band0BoxCap560360_16.Valid model_relativeHlawka320Band0BoxCap560360 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560360_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_17_valid : leaf_relativeHlawka320Band0BoxCap560360_17.Valid model_relativeHlawka320Band0BoxCap560360 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560360_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560360_18_valid : leaf_relativeHlawka320Band0BoxCap560360_18.Valid model_relativeHlawka320Band0BoxCap560360 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560360) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560360_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560360 : tree_relativeHlawka320Band0BoxCap560360.Valid model_relativeHlawka320Band0BoxCap560360 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560360_0_valid,leaf_relativeHlawka320Band0BoxCap560360_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560360_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560360_3_valid,leaf_relativeHlawka320Band0BoxCap560360_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560360_5_valid,leaf_relativeHlawka320Band0BoxCap560360_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560360_7_valid,leaf_relativeHlawka320Band0BoxCap560360_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560360_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560360_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560360_11_valid,leaf_relativeHlawka320Band0BoxCap560360_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560360_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560360_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560360_15_valid,leaf_relativeHlawka320Band0BoxCap560360_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560360_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560360_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560360 (p : ℝ) (hpa : (411/128 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7992937/6850000 : ℝ) (19703743/8562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560360.orders model_relativeHlawka320Band0BoxCap560360.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560360,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560360.orders model_relativeHlawka320Band0BoxCap560360.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560360.orders model_relativeHlawka320Band0BoxCap560360.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560360.caps j).Valid (411/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560360_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560360.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560360.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560360,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560360.signs i (model_relativeHlawka320Band0BoxCap560360.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560360 p (411/128 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320Band0BoxCap560360,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560360 valid_relativeHlawka320Band0BoxCap560360
private def cap_relativeHlawka320Band0BoxCap560361_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(313693/100000000:ℚ),(33891/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560361_2_valid : cap_relativeHlawka320Band0BoxCap560361_2.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560361_2) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(68016769/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560361_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996926122173/10000000000000:ℚ),(313663/100000000:ℚ),(559603/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560361_4_valid : cap_relativeHlawka320Band0BoxCap560361_4.Valid (411/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560361_4) (p:=(411/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3149013363/2500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(68016769/500000000000:ℚ)⟩,⟨(3149013363/2500000000000:ℚ),(3149013363/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560361 : ChartReplay 128 171 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 23251911937189294788823810569057470059875927360830690944493512398848644760251409922375173358367538650114508869961544224873705719683438440835187778953209984873756362240842407841936600664823466402458519226140826086639320458549779497695916866472088440734605965343909687238310246852079290579037615985640607897456859780718488422228092135679051763465048169135216564646907264924455929621040531472833478162024264481458923045076750298456953823000336883641289009700884998790702480720148417905264255005223486179592062818406750639127264566847162906175576970107295209392043676071804233457674355981338368123788299676712297595366550286720025691591936968669453739403652116662353275476781000623544354260833246728272457623884212218703769256015618322870792132965556641825259785229021585771506097663342238125365884173472090683078889607893371144197258920119298107881485463070996358713871724755392931987683893237846726710412783078062860498267966938753881971248540719863998414128157445682226230069060092377543633358926121957409449392982824812911211159717876613917859970059273875027870740376024394019442131574806318106519500984114788284997769927684526777993552433101763008614731490779954768315030405854364553303237290101802083827883628009796342532828213651479804073709217655818987253572931702955178531318508727904863541233590474988386395590167878779220341636383860879356327290619311815242177594900345806414345602305688623741233191769123886815339679871328523688766779152483401550912157432982825778318078076903367126576384387104784778035078758373762821436170711386253270420261147076253055966098180215140373225949421897383120662563144975316315722492057023836112350911881892516242658920229854125470657985662034905004975254818392074177264327941137130211130417869985808956084064393101199870114005295419908500044756352611388058497430295622354121181388295274537079061065014447965476065425207589549644725627622575058181475926513163043891110025934246293458967805665230113073221737597865178205030300627526881485190667378738074042698992670684470973723161466392077705281559168292446303582948889186521652201718564867707214574039587967948883438452836108175528108571883793947049386102632954414504110984400167710635063594014829889320473338325280472725007179754078170364600169895195113881685707912351119348458906633151273567271356340122951650975509352312354528294649619884613983546862698002927990225293220834789415572257868172562688932852799287386328435186676015755528882046391458244479507891104249009561530498852365189850427245496266283542307440242114939619423132446674290576613832415140470878487518593216935115074343328478918909425782400398517212289717436585750790093357284267449289730821490433987069060042185480807983516942071215632822829552884104513250140737129727277644133445911487391398583427727440892178312024176083433509707865083330192676345721645905027102910364471923393652307126611265056786586189753487805894896601326083721660018017271984172193757354396334843525605959557779284969934382851383137446187147064397816522539240203670922704338159455099163229557988169196808521960431870537340997338648514487859193078528006793132759799325996703111262446637249870075695559896531803151427786811723200962399101540248561233852462601013136769083070888923297717340000054706199058720853576633608646938057685752859919193419638616500972936531779562629053255767749193607175110313490285047362638204861759419414130402025962487310298888335036678363838175680497447754583303541341530739436518329170826336496525099735457717838089253395331460593610113017375020642349579063961733838913993522127246058591085846469869454730675982352653455998974772793556235188588703470994949657467342263883469960100614531816638902478495377083394502717949829644307281697024834980709186199938144908700952393914529369077645168748845062631808878639512006753891825216837864307415343602134929804763367610839182544634354392948051969217618781970340555820904325554623292567764854462433224633332894291477297141612841701516016987511965656184663317968648737506247287585093968149331932637439885115252428245357448570104895548089970139497033484825158036266743354356796242455335277888978366443212508962886881868649138837474431968621195569120153462703258674779110676171253838372833106036023158205925012215763872990908628872486548800864092441524542397277577084587682878452253235858602527098827188826719537412623352285900640140276504575226282832374740993303408621606251360547746065640069266837102056258691127433206734978257 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560360_0,cap_relativeHlawka320Band0BoxCap560360_1,cap_relativeHlawka320Band0BoxCap560361_2,cap_relativeHlawka320Band0BoxCap560360_2,cap_relativeHlawka320Band0BoxCap560361_4,cap_relativeHlawka320Band0BoxCap560360_3,cap_relativeHlawka320Band0BoxCap560360_4,cap_relativeHlawka320Band0BoxCap560360_5,cap_relativeHlawka320Band0BoxCap560360_7,cap_relativeHlawka320Band0BoxCap560360_8,cap_relativeHlawka320Band0BoxCap560360_9,cap_relativeHlawka320Band0BoxCap560360_10,cap_relativeHlawka320Band0BoxCap560360_11,cap_relativeHlawka320Band0BoxCap560360_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560361_0 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473799378769107774073140676967655312401627122654754288045536220737282720834708039647301261434732394823023379242732501915578591600557048537012524071450353656468471209504206810505078591423665845362783173704286168873015466472144138346763473553887361 (-68517265790928972805533/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_1 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473648020050867585647065163946202243426274372049660518259687529557051562914733825249129595318276434450190354965741950473701379118458731454998357572224083787730500661367899302367336530482437456804073091234359487765453858818847806383368864598315137 (-2740571294511140552271/685000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_2 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473821336332259745679279986698824677197792316965975043725687781440068317166520566368185474820254141677187426913192735585400784834967618931548481792077988015872183515402870868431217960267903511137889524865053363350321121252907829269431926370676865 (-68517697985041072780533/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_3 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473836573787115891631713540569136314100308366844662871252587334063123444766875611954938484399401634492250135264794190527718213884098036749377213633200401741573484723882638776712273865595038119123869234152921980657366732527272647493299737422577923 (-34258999372270340868033/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_4 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473628849509372837852804037852523024022093795274757349141575579043996171435499998383436419563211333048417358516028789569495692614578544028711107884967897473160626437582912301820806398794926043082861463741292097365148075879112213031846748878475395 (-68513900633477470302237/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_5 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473798180610263793469337414590056603138799360256481532017463645181120587520475624521280228621611651168488323914704459902962870491118686203198941671931260662406100743343434912631052820925869327472083769739392775022065916347661538205958508360876294 (-68517240946716210359451/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_6 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473707511242135950131407581358512447714987683571191428113759126909399187908493607863871390157300650312190531433194884849920105361722954782222796577119161751583217452454339742563417241996003838422744098199808485442565261689320163322865048789135491 (-68515452190129455130533/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_7 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473879785646272536963061400974023233879023824966249103065985631670915797452334159115921693264196514238673583065158501537016947578718509786923660730447280089325563810808937809020455717527012913358879499279920588258542262432845712874314643761905926 (-68518850865102950683209/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_8 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473556803697179682229801082961324522582350442404305587436401831292715168547510493021390592019496264169066627921223329675244867916387087713205840756005861887489773824011021241538286028798521745178750794081283911661399527145387067166772305056460931 (-68512480552356530202237/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_9 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473700530664526181474853767846444713050108259817834796318196808357494273707414945851350813621662207856370219994140665112751040877277487715207229724792772991024635837370908900233975587911759984146651359622603686252630183195650495300136969607159939 (-68515315700478910697763/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_10 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473597410863198671163373351450932915963404771152324767464573794904158713162010546413485929834936621298877414187524391598893695731843598252705792078691002434847492994159070530336193320560474344134226671104633401345896090402567242879635079581048963 (-8564160207740421872691/2140625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_11 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473690841206053376463729084420775876752151667841368438837506632615545035610769261683178201107475722580198006325626166562069689434944581714775515534461543136538780011090250695312885164821987189240419593437437236552368243215553444536910754793242886 (-34257561514800461067723/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_12 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473780520790789591552930176916143376255454401808774482294171454735236277100733767152190785722863420723429373288597882140258517434295847788098682976568884997751372733662985433770129606991949272429726920414027466454830082723350721334904056159256838 (-34258446306055299455223/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_13 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473724311512874417860255741205386410110968777075301502423551527860831945197111843513468503938379400212354508621054812947176726584693055156101265310065205191175258674036842861523623118941073415339260005040183511449922077362776041328202995509870854 (-34257891743014085851959/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_14 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3468867470453394309674610796386242711861003724323952210703640155213622740164064733484838638819794720805134233372312398224963785043621710053550092893491144749989318583566066927909885960070867682430961804688898417210036691520771121769827796782792961 (-68419988144259246228639/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_15 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3472979864167148052361929872792243383767805291826083478665308377035207460780074033209200715016121860692625934328323108155777794164629654514690646317424655880279884027696080622086166563106158790548501690350797192549522805891820527376010570748248321 (-17125275153957096352293/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_16 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3468652036283963135881095955750936063387989104936132662150106830538751721513705415926810778846038159112356419976311818543117787188713450643036093798826814605185994486764820772097245768706866025840633970293191834868118027762601017300650160232710401 (-17103934577360669730303/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_17 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473118876639914450958779563718428197462158098921018155750515101470284700190404466974047425236290231921804074736551891340316270142032803571981601359043168724624858510188541820551001547268444604324489948681806101503203666135491764462498429488955520 (-17125960601309471808543/4281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_18 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3471898551857903195633187126838369734242011001427366899044996295510087078356455568157438621775665984311988417257042179619067030571746853660043818925127931554929329892278745998558013444728053494990566421647711580359111904984835010438743393206501504 (-13695954632487971742849/3425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_19 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3470372774711617203418389180058256709404011157718775349389503689720581952114367468566829030700815800136620571806221964286157040006206474634026220316434344018385947023299094907704233323579625297347733553875768301450553694349758267651752309634543744 (-34224838553938507492803/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_20 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473442822325467678595465463433583386171309681140764576241249034271120511873939477502992587585966836723407010661911914711407315001148959583817440081932993364080308776153229109472037267364778394918660115889054571829182702046285482156908635735310593 (-2140944750887700274377/535156250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_21 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3472953765141906140109657513284948000265845354269063272750946055192650281645563771833464806327309376978100573608863433207487968133420934402051665193852411840646469375774681340585675968898439722447453433525690693825058738160150485039703832047239432 (-68500586827552975435137/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_22 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3472727391261296381113223541113556604528078580909666568390138528815093359359790126837126600355794497706865305363556544860958373115203160809353849304561776236656931436174398370740050852443604554409786041691138063827073227108709335672365696023118089 (-34248060265916233333767/8562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_23 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3473198397921412916437748019904675710040401564467994270211841322257281966855632657107566044935891665243919182518357494046983885968039902944796911896810741318197371133821242152130370763779478080673666310692222357117213247804572220031787635144044674 (-68505411687682432037031/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_24 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3471917149366907314737853541838088202361881742239118941008971450118983591855231087001908962511464712585809318123042976669444566112393160190960846655177495540012528636121809984407551985795068982779069145684695364711714129282422927371936757389262978 (-68480140078991490985137/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_25 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3470101313592791356974569503411899079960002375711768057473457846955793763306938461254568286580867661234301134070508291865935459761534891384367414960148160972593384446916496846315445019901685255150692201719849039684111211911929056539583830856360066 (-68444324462301468812031/17125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560361_26 : ReplayLeaf 171 14 := (decodeReplayLeaf 16 3467733256826520595824579750011077415021179422114789273934596940237907353297917536757841422592395371719866576139962772258943433021924985078157778311369044278478822589501679253621911104208980939920098479384726358806748351275050829510467565757489282 (-2735904638622559369041/685000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560361 : ChartTree 171 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560361_0)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560361_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560361_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560361_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560361_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560361_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560361_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560361_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560361_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560361_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560361_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560361_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560361_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560361_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560361_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560361_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560361_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560361_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560361_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560361_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560361_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560361_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560361_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560361_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560361_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560361_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560361_26))

private def supportIndex_relativeHlawka320Band0BoxCap560361 {n : ℕ} (start : ℕ) (h : start+n≤171)
    (j : Fin n) : Fin 171 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560361_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560361.support (supportIndex_relativeHlawka320Band0BoxCap560361 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560361_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560361.support (supportIndex_relativeHlawka320Band0BoxCap560361 64 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560361_through171 : ∀ j : Fin 43, ((model_relativeHlawka320Band0BoxCap560361.support (supportIndex_relativeHlawka320Band0BoxCap560361 128 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560361 : ∀ j, ((model_relativeHlawka320Band0BoxCap560361.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560361 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560361_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560361 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560361_through128 a
    rwa [hEq] at hValid
  by_cases ht171 : j.val<171
  · let a : Fin 43 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560361 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560361_through171 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560361_0_valid : leaf_relativeHlawka320Band0BoxCap560361_0.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560361_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_1_valid : leaf_relativeHlawka320Band0BoxCap560361_1.Valid model_relativeHlawka320Band0BoxCap560361 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560361_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_2_valid : leaf_relativeHlawka320Band0BoxCap560361_2.Valid model_relativeHlawka320Band0BoxCap560361 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560361_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_3_valid : leaf_relativeHlawka320Band0BoxCap560361_3.Valid model_relativeHlawka320Band0BoxCap560361 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560361_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_4_valid : leaf_relativeHlawka320Band0BoxCap560361_4.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560361_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_5_valid : leaf_relativeHlawka320Band0BoxCap560361_5.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560361_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_6_valid : leaf_relativeHlawka320Band0BoxCap560361_6.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560361_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_7_valid : leaf_relativeHlawka320Band0BoxCap560361_7.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560361_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_8_valid : leaf_relativeHlawka320Band0BoxCap560361_8.Valid model_relativeHlawka320Band0BoxCap560361 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560361_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_9_valid : leaf_relativeHlawka320Band0BoxCap560361_9.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560361_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_10_valid : leaf_relativeHlawka320Band0BoxCap560361_10.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560361_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_11_valid : leaf_relativeHlawka320Band0BoxCap560361_11.Valid model_relativeHlawka320Band0BoxCap560361 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560361_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_12_valid : leaf_relativeHlawka320Band0BoxCap560361_12.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560361_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_13_valid : leaf_relativeHlawka320Band0BoxCap560361_13.Valid model_relativeHlawka320Band0BoxCap560361 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560361_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_14_valid : leaf_relativeHlawka320Band0BoxCap560361_14.Valid model_relativeHlawka320Band0BoxCap560361 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560361_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_15_valid : leaf_relativeHlawka320Band0BoxCap560361_15.Valid model_relativeHlawka320Band0BoxCap560361 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560361_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_16_valid : leaf_relativeHlawka320Band0BoxCap560361_16.Valid model_relativeHlawka320Band0BoxCap560361 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560361_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_17_valid : leaf_relativeHlawka320Band0BoxCap560361_17.Valid model_relativeHlawka320Band0BoxCap560361 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560361_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_18_valid : leaf_relativeHlawka320Band0BoxCap560361_18.Valid model_relativeHlawka320Band0BoxCap560361 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560361_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_19_valid : leaf_relativeHlawka320Band0BoxCap560361_19.Valid model_relativeHlawka320Band0BoxCap560361 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560361_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_20_valid : leaf_relativeHlawka320Band0BoxCap560361_20.Valid model_relativeHlawka320Band0BoxCap560361 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560361_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_21_valid : leaf_relativeHlawka320Band0BoxCap560361_21.Valid model_relativeHlawka320Band0BoxCap560361 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560361_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_22_valid : leaf_relativeHlawka320Band0BoxCap560361_22.Valid model_relativeHlawka320Band0BoxCap560361 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560361_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_23_valid : leaf_relativeHlawka320Band0BoxCap560361_23.Valid model_relativeHlawka320Band0BoxCap560361 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560361_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_24_valid : leaf_relativeHlawka320Band0BoxCap560361_24.Valid model_relativeHlawka320Band0BoxCap560361 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560361_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_25_valid : leaf_relativeHlawka320Band0BoxCap560361_25.Valid model_relativeHlawka320Band0BoxCap560361 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560361_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560361_26_valid : leaf_relativeHlawka320Band0BoxCap560361_26.Valid model_relativeHlawka320Band0BoxCap560361 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560361) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560361_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560361 : tree_relativeHlawka320Band0BoxCap560361.Valid model_relativeHlawka320Band0BoxCap560361 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560361_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560361_1_valid,leaf_relativeHlawka320Band0BoxCap560361_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560361_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560361_4_valid,leaf_relativeHlawka320Band0BoxCap560361_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560361_6_valid,leaf_relativeHlawka320Band0BoxCap560361_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560361_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560361_9_valid,leaf_relativeHlawka320Band0BoxCap560361_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560361_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560361_12_valid,leaf_relativeHlawka320Band0BoxCap560361_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560361_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560361_15_valid,leaf_relativeHlawka320Band0BoxCap560361_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560361_17_valid,leaf_relativeHlawka320Band0BoxCap560361_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560361_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560361_20_valid,leaf_relativeHlawka320Band0BoxCap560361_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560361_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560361_23_valid,leaf_relativeHlawka320Band0BoxCap560361_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560361_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560361_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560361 (p : ℝ) (hpa : (411/128 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7992937/6850000 : ℝ) (19703743/8562500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560361.orders model_relativeHlawka320Band0BoxCap560361.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560361,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560361.orders model_relativeHlawka320Band0BoxCap560361.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560361.orders model_relativeHlawka320Band0BoxCap560361.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560361.caps j).Valid (411/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560360_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560361_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560361_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560360_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560361.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560361.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560361,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560361.signs i (model_relativeHlawka320Band0BoxCap560361.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560361 p (411/128 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320Band0BoxCap560361,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560361 valid_relativeHlawka320Band0BoxCap560361
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (411/128 : ℝ)≤p) (hb : p≤(257/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7992937/6850000 : ℝ) (19703743/8562500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560360 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560361 p ha hb X h he ht

#print axioms solution
