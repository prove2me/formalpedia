-- Prove2me | solution 1 for Hlawka320.b1r56p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:45:38.206999+00:00
-- url     : https://prove2.me/submissions/78875b58-0c55-4749-abfd-4f7943f48900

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

def gridExponentsRelative417d128n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112921823582, 10112921823585), (10226232020545, 10226232020548), (10339928923708, 10339928923711),
  (10454010885740, 10454010885743), (10568476278775, 10568476278778), (10683323494040, 10683323494043), (10798550941485, 10798550941488),
  (10914157049431, 10914157049434), (11030140264226, 11030140264229), (11146499049901, 11146499049904), (11263231887849, 11263231887852),
  (11380337276502, 11380337276505), (11497813731018, 11497813731021), (11615659782980, 11615659782983), (11733873980098, 11733873980101),
  (11852454885921, 11852454885924), (11971401079554, 11971401079557), (12090711155385, 12090711155388), (12210383722815, 12210383722818),
  (12330417405999, 12330417406002), (12450810843588, 12450810843591), (12571562688480, 12571562688483), (12692671607581, 12692671607584),
  (12814136281561, 12814136281564), (12935955404626, 12935955404629), (13058127684293, 13058127684296), (13180651841164, 13180651841167),
  (13303526608712, 13303526608715), (13426750733071, 13426750733074), (13550322972829, 13550322972832), (13674242098824, 13674242098827),
  (13798506893950, 13798506893953), (13923116152960, 13923116152963), (14048068682282, 14048068682285), (14173363299831, 14173363299834),
  (14298998834830, 14298998834833), (14424974127633, 14424974127636), (14551288029552, 14551288029555), (14677939402690, 14677939402693),
  (14804927119772, 14804927119775), (14932250063987, 14932250063990), (15059907128825, 15059907128828), (15187897217927, 15187897217930),
  (15316219244928, 15316219244931), (15444872133312, 15444872133315), (15573854816265, 15573854816268), (15703166236531, 15703166236534),
  (15832805346274, 15832805346277), (15962771106939, 15962771106942), (16093062489121, 16093062489124), (16223678472430, 16223678472433),
  (16354618045364, 16354618045367), (16485880205179, 16485880205182), (16617463957773, 16617463957776), (16749368317556, 16749368317559),
  (16881592307336, 16881592307339), (17014134958198, 17014134958201), (17146995309396, 17146995309399), (17280172408233, 17280172408236),
  (17413665309957, 17413665309960), (17547473077648, 17547473077651), (17681594782115, 17681594782118), (17816029501792, 17816029501795),
  (17950776322632, 17950776322635), (18085834338013, 18085834338016), (18221202648633, 18221202648636), (18356880362418, 18356880362421),
  (18492866594424, 18492866594427), (18629160466748, 18629160466751), (18765761108431, 18765761108434), (18902667655372, 18902667655375),
  (19039879250240, 19039879250243), (19177395042386, 19177395042389), (19315214187756, 19315214187759), (19453335848812, 19453335848815),
  (19591759194446, 19591759194449), (19730483399900, 19730483399903), (19869507646690, 19869507646693), (20008831122524, 20008831122527),
  (20148453021225, 20148453021228), (20288372542660, 20288372542663), (20428588892663, 20428588892666), (20569101282962, 20569101282965),
  (20709908931110, 20709908931113), (20851011060410, 20851011060413), (20992406899853, 20992406899856), (21134095684041, 21134095684044),
  (21276076653129, 21276076653132), (21418349052754, 21418349052757), (21560912133971, 21560912133974), (21703765153191, 21703765153194),
  (21846907372115, 21846907372118), (21990338057677, 21990338057680), (22134056481982, 22134056481985), (22278061922242, 22278061922245),
  (22422353660725, 22422353660728), (22566930984689, 22566930984692), (22711793186334, 22711793186337), (22856939562738, 22856939562741),
  (23002369415806, 23002369415809), (23148082052216, 23148082052219), (23294076783365, 23294076783368), (23440352925315, 23440352925318),
  (23586909798745, 23586909798748), (23733746728895, 23733746728898), (23880863045521, 23880863045524), (24028258082841, 24028258082844),
  (24175931179490, 24175931179493), (24323881678471, 24323881678474), (24472108927108, 24472108927111), (24620612276996, 24620612276999),
  (24769391083963, 24769391083966), (24918444708015, 24918444708018), (25067772513302, 25067772513305), (25217373868065, 25217373868068),
  (25367248144600, 25367248144603), (25517394719209, 25517394719212), (25667812972164, 25667812972167), (25818502287664, 25818502287667),
  (25969462053790, 25969462053793), (26120691662472, 26120691662475), (26272190509445, 26272190509448), (26423957994209, 26423957994212),
  (26575993519994, 26575993519997), (26728296493723, 26728296493726), (26880866325967, 26880866325970), (27033702430919, 27033702430922),
  (27186804226349, 27186804226352)
]

def supportGridRelative417d128n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative417d128n128[i.val]!⟩

theorem supportGridValidRelative417d128n128 : supportGridRelative417d128n128.Valid (417/289:ℚ) (417/289:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (521/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (474439429127/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (820298813893/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2474439429127/2000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2474439429127/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(521/160:ℚ)) ⟨2474439429127, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14012794773421/10000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14012794773421/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(521/160:ℚ)) ⟨14012794773421, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (521/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(801404527/677300000:ℚ),(765615759/338650000:ℚ),(71317/100000:ℚ),(474439429127/2000000000000:ℚ),(820298813893/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560170_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(140761/50000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_0_valid : cap_relativeHlawka320Band1BoxCap560170_0.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_0) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(14737/25000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_1_valid : cap_relativeHlawka320Band1BoxCap560170_1.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_1) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499860890969/500000000000:ℚ),(504097/100000000:ℚ),(281499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_2_valid : cap_relativeHlawka320Band1BoxCap560170_2.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_2) (p:=(521/160:ℚ)) (caps:=![⟨(74983261/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997217818457/10000000000000:ℚ),(504097/100000000:ℚ),(58943/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_3_valid : cap_relativeHlawka320Band1BoxCap560170_3.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_3) (p:=(521/160:ℚ)) (caps:=![⟨(74983261/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(74983261/625000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(74983261/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249860903297/250000000000:ℚ),(100811/20000000:ℚ),(100811/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_4_valid : cap_relativeHlawka320Band1BoxCap560170_4.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_4) (p:=(521/160:ℚ)) (caps:=![⟨(74983261/625000000000:ℚ),(74983261/625000000000:ℚ)⟩,⟨(74983261/625000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(74983261/625000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994705474213/2000000000000:ℚ),(2399333/100000000:ℚ),(281299/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_5_valid : cap_relativeHlawka320Band1BoxCap560170_5.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_5) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(335107/25000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_6_valid : cap_relativeHlawka320Band1BoxCap560170_6.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_6) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973527368457/10000000000000:ℚ),(133937/10000000:ℚ),(2399333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_7_valid : cap_relativeHlawka320Band1BoxCap560170_7.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_7) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560170_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(335107/25000000:ℚ),(335107/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560170_8_valid : cap_relativeHlawka320Band1BoxCap560170_8.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560170_8) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560170 : ChartReplay 128 135 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative417d128n128 (by decide) (417/289:ℚ) 243855529414393747481670950385543385249434423185728523239279209208500957287624401634458325043701479948473110185574840292422883101512008536128951156237989844925691711839922636858339901710201470242845256451374043326980520772169527307606558372122275476993068426333493430752667290769046107965674378677553464070747801710536379253271324062088885678623069023213746456931762940620900382639190145151465833919561722007398878777396993652404511207383439143757321115287918692750610751056850520344476198276032711228175405611383097743213845383227802981134254262485792213620884933955669262810668408450896426352234215429368846713352120069705522098777264575477365389234496331352996938661109131287858630753512534345227007316906438640258290567353295155241675858614932850289604680679409913200648322370462654763823005999961178881042040189302701652851957227243035754641676557212402756447770154923245877110425432493361974079688959326142212659337223287840962460542048242167421354469464318604762467072870947232825334324857969952117899740848872044222180422029862877139075822932429735432797072322779775663078457838948114074589698693540797556278311455664589104692729287508385146731240373359148083652583092900550766822739382938665871469041008042117097419763459872434384670710885608212930946366744683754573431289324851435990609500643325578160361612945981252013204114617035018035652383861421528894180776635422126133819571294349791716850882610336813305230590142476593692676255539512994524965033777714722062888246337575463349881627337989429853709675918401117686630909450311782359307931694901534148149653302296841678400140355147778760621067580655943675029555888355052813301231985141926337577809214844428724632122136266284952919472032138448845513837529776658347319566848478238715332294414920702047682587379120080635183891958817124523600537344526154036241623147226008600108248392759387515769614619766770774513055384262898105215275416361894181014637612495821864916257036373524793557971662666623854513156246240207409303340550671476754979868859066870540208289566544428414730585217499261175631794750051241835492592929663526208220416438283355929461479437931854617821907370761347364242227319022811602033023151887808038113272899169665747791813317729973250986916441947164053919386579485122504121700701862549266375795141833031389384557497503457031370934282455589924302803915634237580006109884128184057078934951911317671844056278406321344894378271795841324767085308550816445227823734587422533219352007011263857916917451897395393773622661169960257358102661152455428074565487397061703236602735994272356598327537061868430175406626112362953522392537522777449588683526336552325518879027619803236764651331939341016438755515272250806265506447932218330441401980080058996078767120074262178919743028618446215519402566754430669379540406231950557195756533515330628238273065251506757580744944487835330919811295733153481870472185973344920537107524555783923466591555630950732627374896660047702146506694987369525061861412966943393155160163440173839259223413109345937963910677994685249352912466882279105796913160700511508377174649857276461035633865801182609472667605099238767692369903820158430453132127541676805163172139128825163586799888298890465635211977058863058025682569583333425122037941537094115346624455669478540997558759395866853986707735263431841648061373079920878717145169932868475990148745464863880200395529362692603283327462598002405618634278197524384188477425986166166262871531917583155014566756211037589571000495620169789781125910931131257102466 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560170_0,cap_relativeHlawka320Band1BoxCap560170_1,cap_relativeHlawka320Band1BoxCap560170_2,cap_relativeHlawka320Band1BoxCap560170_3,cap_relativeHlawka320Band1BoxCap560170_4,cap_relativeHlawka320Band1BoxCap560170_5,cap_relativeHlawka320Band1BoxCap560170_6,cap_relativeHlawka320Band1BoxCap560170_7,cap_relativeHlawka320Band1BoxCap560170_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560170_0 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559008476578722243479844218677948927030053833518544619225604608865268139638844596581234092000854439153969977023460708994342475135077940604553486281602372217290427494966726877644691177941684909644641803517919715596270608981589638061930731189158144 (-694088438177024376468321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_1 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558917624882073626878228185224834746592426035128338274071644519168614556485705688630386228501637500366722389335834439049218965614422974991273867988425081176578057621206696977550389034631414857425508394146077467173244198238620829143004365638713600 (-347035360232054755258797/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_2 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559123395639963311661107308351199856372464652637440496257332420063507995852346841505247021055938715033967450363485917508827008696024166136630850357031069522845434250912189436083804313682645566905832958717146274421023984384746624074302062072746113 (-694110863236677605766867/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_3 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559161893004541112967137900554675512901495092581226451115403359397637909308200470558695390594083635886775364810806615189292864063028056884577317045050183565415994615171431979418310462795716524808463792740460621556396208845395248085053737237221507 (-694118373553821769724367/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_4 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559131704611073162748073362607273802498178226041299101286800128120399060896764583708817401270949552216281344445971872414955356699367172059659122470925094207201647670260818414183718067488192305436120142232057634291690966439917030552397303595778308 (-694112474785787690999367/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_5 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559136731668829181583175018556696174937939074627124257030117314731675699123708968761127161080379187498237009268000875944215844004938335911912232085650201788823813831292561608983404092162324825936470750991709305139917533236249916779757375608176900 (-34705673409624665558307/8466250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_6 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558996885694258205659078709525821559412660978274737063300328590403080117335328942103112322981272383985681163974523790634864070199105940796599327986101330478407055577394296502877926001525053703138883443831562887184053523321943801780415687914537216 (-694086185189972594807529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_7 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558982820351314040622389527461749626213756462185401093117264495057832734467281852490960185595614032520239432581021228286955804522064178677051498212252546394898256199564957980853803805750301656920873705300572198917753361487732776534972794957316352 (-694083466674080968337529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_8 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558685025784864239319447846427709428410378833348404802739971327277831834317809125930550704253272661851293903185754521501739959562190134297854840843869205900392960345842947195754575611791844201902413148576369849891633700131463541208365358130249984 (-694025357786989187559237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_9 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3557988192229696999676541948460369034306475650773822029424007968673825483368113815745332369658720654629038703788282263282593050610366158030618972159958048746609344064956362581245010428495318326656639548480697691730419578427132393646748915659341952 (-693889469899554409697529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_10 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3557269531346034402243604913467942926824134980923974107106678838971822406006544527521779582170553432258419967692334807075250455326212332159650414457404015298121915997101570881172476800181197377455971217616972153732816603636220316244193345778483328 (-693749318146408939014237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_11 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558851621957960857631787688277637075798315262406324986593430274335989568080963586933059807058647872299528842012025123700812586075452012720720126034338841503003285099495588482074734328065429234983148129029168875015413653798501174029776308628914304 (-694057855680515915896737/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_12 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558718470044754401008620413578869891933576193032910882403918582249076215265920577499979369332451592362821593428480473885305265729159656364027748766950734740432864923224554712421193650211984391412564108935758654674367918805448843423208095241564290 (-694031886923241607203321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_13 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558147599449733597935884787665604383199442470866323614468648035613607989892608049459935557308900295920932938982070882970421416811602448560317108572149899141806692041367472403799288989665480289068787563714682525178514154628664498333996088057700482 (-693920556617335271590029/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_14 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3558737197788415358423170247955923696187113260265459387516261377430901608300466732573210262230469683568435275879399873827822118749098248941345236913983534287037229232924025214305860010780646056043227881286624285778348867185447020369730876585394440 (-347017770317771426886279/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_15 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3559161293925118881061301833655718850299707483072947484423570367426371927583271299971078875013467827746508780885688441619685259550725798674803181551729800395036618075213082791641811101166972860597515481969529417871321397236458098496192924636528902 (-694118250350494542243321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_16 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3549929115379620905096626797160440156700024393429545871697838826325503960275603530451459083985045053768104813575801674718377251813995702440383237887760172494809819940800124383150625527450996558393818264805576092901714083380326679497828300619628806 (-346158883710522587262357/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560170_17 : ReplayLeaf 135 9 := (decodeReplayLeaf 16 3556030218351048939544011101708349656913976544383756881452537702017901125103601718003828172977160434327036582183425111574495508068609495372217569609638543746667528099931462503684066595045947750325770844298900678653549579287604330192809462439817346 (-138701521820488541269233/33865000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560170 : ChartTree 135 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560170_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560170_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560170_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap560170_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560170_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560170_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560170_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560170_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560170_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560170_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560170_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap560170_11)))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560170_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560170_13)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560170_14))
    (.split 0 true
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560170_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560170_16))
      (.leaf leaf_relativeHlawka320Band1BoxCap560170_17))

private def supportIndex_relativeHlawka320Band1BoxCap560170 {n : ℕ} (start : ℕ) (h : start+n≤135)
    (j : Fin n) : Fin 135 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560170_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560170.support (supportIndex_relativeHlawka320Band1BoxCap560170 0 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560170_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560170.support (supportIndex_relativeHlawka320Band1BoxCap560170 64 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560170_through135 : ∀ j : Fin 7, ((model_relativeHlawka320Band1BoxCap560170.support (supportIndex_relativeHlawka320Band1BoxCap560170 128 (by decide) j)).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560170 : ∀ j, ((model_relativeHlawka320Band1BoxCap560170.support j).witness).Valid supportGridRelative417d128n128 (417/289:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560170 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560170_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560170 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560170_through128 a
    rwa [hEq] at hValid
  by_cases ht135 : j.val<135
  · let a : Fin 7 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560170 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560170_through135 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560170_0_valid : leaf_relativeHlawka320Band1BoxCap560170_0.Valid model_relativeHlawka320Band1BoxCap560170 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560170_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_1_valid : leaf_relativeHlawka320Band1BoxCap560170_1.Valid model_relativeHlawka320Band1BoxCap560170 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560170_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_2_valid : leaf_relativeHlawka320Band1BoxCap560170_2.Valid model_relativeHlawka320Band1BoxCap560170 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560170_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_3_valid : leaf_relativeHlawka320Band1BoxCap560170_3.Valid model_relativeHlawka320Band1BoxCap560170 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560170_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_4_valid : leaf_relativeHlawka320Band1BoxCap560170_4.Valid model_relativeHlawka320Band1BoxCap560170 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560170_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_5_valid : leaf_relativeHlawka320Band1BoxCap560170_5.Valid model_relativeHlawka320Band1BoxCap560170 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560170_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_6_valid : leaf_relativeHlawka320Band1BoxCap560170_6.Valid model_relativeHlawka320Band1BoxCap560170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560170_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_7_valid : leaf_relativeHlawka320Band1BoxCap560170_7.Valid model_relativeHlawka320Band1BoxCap560170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560170_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_8_valid : leaf_relativeHlawka320Band1BoxCap560170_8.Valid model_relativeHlawka320Band1BoxCap560170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560170_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_9_valid : leaf_relativeHlawka320Band1BoxCap560170_9.Valid model_relativeHlawka320Band1BoxCap560170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560170_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_10_valid : leaf_relativeHlawka320Band1BoxCap560170_10.Valid model_relativeHlawka320Band1BoxCap560170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560170_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_11_valid : leaf_relativeHlawka320Band1BoxCap560170_11.Valid model_relativeHlawka320Band1BoxCap560170 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560170_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_12_valid : leaf_relativeHlawka320Band1BoxCap560170_12.Valid model_relativeHlawka320Band1BoxCap560170 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560170_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_13_valid : leaf_relativeHlawka320Band1BoxCap560170_13.Valid model_relativeHlawka320Band1BoxCap560170 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560170_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_14_valid : leaf_relativeHlawka320Band1BoxCap560170_14.Valid model_relativeHlawka320Band1BoxCap560170 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560170_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_15_valid : leaf_relativeHlawka320Band1BoxCap560170_15.Valid model_relativeHlawka320Band1BoxCap560170 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560170_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_16_valid : leaf_relativeHlawka320Band1BoxCap560170_16.Valid model_relativeHlawka320Band1BoxCap560170 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560170_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560170_17_valid : leaf_relativeHlawka320Band1BoxCap560170_17.Valid model_relativeHlawka320Band1BoxCap560170 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560170_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560170 : tree_relativeHlawka320Band1BoxCap560170.Valid model_relativeHlawka320Band1BoxCap560170 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560170_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560170_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560170_2_valid,⟨leaf_relativeHlawka320Band1BoxCap560170_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560170_4_valid,leaf_relativeHlawka320Band1BoxCap560170_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560170_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560170_7_valid,leaf_relativeHlawka320Band1BoxCap560170_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560170_9_valid,leaf_relativeHlawka320Band1BoxCap560170_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560170_11_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560170_12_valid,leaf_relativeHlawka320Band1BoxCap560170_13_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560170_14_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560170_15_valid,leaf_relativeHlawka320Band1BoxCap560170_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560170_17_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560170 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(417/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560170.orders model_relativeHlawka320Band1BoxCap560170.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560170,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560170.orders model_relativeHlawka320Band1BoxCap560170.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560170.orders model_relativeHlawka320Band1BoxCap560170.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560170.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560170_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560170_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560170.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560170.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560170,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560170.signs i (model_relativeHlawka320Band1BoxCap560170.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560170 p (521/160 : ℝ) (417/128:ℚ) (417/289:ℚ) supportGridRelative417d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative417d128n128,support_relativeHlawka320Band1BoxCap560170,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560170 valid_relativeHlawka320Band1BoxCap560170
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (521/160 : ℝ)≤p) (hb : p≤(417/128 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560170 p ha hb X h he ht

#print axioms solution
