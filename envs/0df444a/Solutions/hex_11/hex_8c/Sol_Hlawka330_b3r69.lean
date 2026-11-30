-- Prove2me | solution 1 for Hlawka330.b3r69
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:03.269415+00:00
-- url     : https://prove2.me/submissions/7b1c327e-71fd-4232-9f89-8a9d1af07549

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

def gridExponentsRelative279d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109703771975, 10109703771978), (10219749956070, 10219749956073), (10330136974744, 10330136974747),
  (10440863269732, 10440863269735), (10551927301663, 10551927301666), (10663327549690, 10663327549693), (10775062511131, 10775062511134),
  (10887130701116, 10887130701119), (10999530652251, 10999530652254), (11112260914282, 11112260914285), (11225320053773, 11225320053776),
  (11338706653794, 11338706653797), (11452419313609, 11452419313612), (11566456648382, 11566456648385), (11680817288882, 11680817288885),
  (11795499881202, 11795499881205), (11910503086480, 11910503086483), (12025825580632, 12025825580635), (12141466054083, 12141466054086),
  (12257423211518, 12257423211521), (12373695771623, 12373695771626), (12490282466848, 12490282466851), (12607182043164, 12607182043167),
  (12724393259829, 12724393259832), (12841914889166, 12841914889169), (12959745716335, 12959745716338), (13077884539120, 13077884539123),
  (13196330167715, 13196330167718), (13315081424517, 13315081424520), (13434137143927, 13434137143930), (13553496172148, 13553496172151),
  (13673157366994, 13673157366997), (13793119597702, 13793119597705), (13913381744745, 13913381744748), (14033942699656, 14033942699659),
  (14154801364845, 14154801364848), (14275956653433, 14275956653436), (14397407489078, 14397407489081), (14519152805814, 14519152805817),
  (14641191547887, 14641191547890), (14763522669596, 14763522669599), (14886145135141, 14886145135144), (15009057918470, 15009057918473),
  (15132260003131, 15132260003134), (15255750382126, 15255750382129), (15379528057771, 15379528057774), (15503592041553, 15503592041556),
  (15627941353998, 15627941354001), (15752575024534, 15752575024537), (15877492091364, 15877492091367), (16002691601333, 16002691601336),
  (16128172609805, 16128172609808), (16253934180542, 16253934180545), (16379975385578, 16379975385581), (16506295305105, 16506295305108),
  (16632893027358, 16632893027361), (16759767648495, 16759767648498), (16886918272494, 16886918272497), (17014344011037, 17014344011040),
  (17142043983407, 17142043983410), (17270017316378, 17270017316381), (17398263144119, 17398263144122), (17526780608086, 17526780608089),
  (17655568856927, 17655568856930), (17784627046384, 17784627046387), (17913954339194, 17913954339197), (18043549905000, 18043549905003),
  (18173412920256, 18173412920259), (18303542568138, 18303542568141), (18433938038454, 18433938038457), (18564598527557, 18564598527560),
  (18695523238261, 18695523238264), (18826711379755, 18826711379758), (18958162167523, 18958162167526), (19089874823260, 19089874823263),
  (19221848574795, 19221848574798), (19354082656010, 19354082656013), (19486576306766, 19486576306769), (19619328772827, 19619328772830),
  (19752339305784, 19752339305787), (19885607162984, 19885607162987), (20019131607459, 20019131607462), (20152911907851, 20152911907854),
  (20286947338350, 20286947338353), (20421237178620, 20421237178623), (20555780713734, 20555780713737), (20690577234111, 20690577234114),
  (20825626035446, 20825626035449), (20960926418653, 20960926418656), (21096477689794, 21096477689797), (21232279160027, 21232279160030),
  (21368330145539, 21368330145542), (21504629967489, 21504629967492), (21641177951948, 21641177951951), (21777973429844, 21777973429847),
  (21915015736903, 21915015736906), (22052304213594, 22052304213597), (22189838205075, 22189838205078), (22327617061138, 22327617061141),
  (22465640136156, 22465640136159), (22603906789033, 22603906789036), (22742416383147, 22742416383150), (22881168286306, 22881168286309),
  (23020161870694, 23020161870697), (23159396512823, 23159396512826), (23298871593487, 23298871593490), (23438586497708, 23438586497711),
  (23578540614697, 23578540614700), (23718733337804, 23718733337807), (23859164064471, 23859164064474), (23999832196190, 23999832196193),
  (24140737138459, 24140737138462), (24281878300738, 24281878300741), (24423255096403, 24423255096406), (24564866942710, 24564866942713),
  (24706713260749, 24706713260752), (24848793475406, 24848793475409), (24991107015318, 24991107015321), (25133653312841, 25133653312844),
  (25276431804003, 25276431804006), (25419441928469, 25419441928472), (25562683129506, 25562683129509), (25706154853940, 25706154853943),
  (25849856552121, 25849856552124), (25993787677890, 25993787677893), (26137947688537, 26137947688540), (26282336044773, 26282336044776),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative279d80n128[i.val]!⟩

theorem supportGridValidRelative279d80n128 : supportGridRelative279d80n128.Valid (279/199:ℚ) (279/199:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (223/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1100483589301/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1505693468791/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6100483589301/5000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6100483589301/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(223/64:ℚ)) ⟨6100483589301, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13706660647393/10000000000000 : ℝ) ^ (223/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13706660647393/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(223/64:ℚ)) ⟨13706660647393, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (223/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1949234537/1538700000:ℚ),(2694759153/1282250000:ℚ),(727283/1000000:ℚ),(1100483589301/5000000000000:ℚ),(1505693468791/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0690_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_0_valid : cap_relativeHlawka330Band3Box0690_0.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_0) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(416017/25000000:ℚ),(32731/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_1_valid : cap_relativeHlawka330Band3Box0690_1.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_1) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981245882221/10000000000000:ℚ),(32731/20000000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_2_valid : cap_relativeHlawka330Band3Box0690_2.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_2) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(913903/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_3_valid : cap_relativeHlawka330Band3Box0690_3.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_3) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(81869/50000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_4_valid : cap_relativeHlawka330Band3Box0690_4.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_4) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(5709/625000:ℚ),(416017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_5_valid : cap_relativeHlawka330Band3Box0690_5.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_5) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(249531147189/250000000000:ℚ),(416017/25000000:ℚ),(5709/625000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_6_valid : cap_relativeHlawka330Band3Box0690_6.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_6) (p:=(223/64:ℚ)) (caps:=![⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0690_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000159/10000000000000:ℚ),(913903/100000000:ℚ),(913903/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0690_7_valid : cap_relativeHlawka330Band3Box0690_7.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0690_7) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(79835714739/10000000000000:ℚ),(79835714739/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0690 : ChartReplay 128 53 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 7156852560983304234325399870886610080895955382322609024244093310163655291339458081537559970678288924085520212874869044482583852318465191302779902025759709332001107628796459184530155391928155818723803146449487886673122121557117145919384936791880245891282357333409400251257969431596357816159872058137634488364785844679008419016290308683392223773519317396668428538661254660369724217636648529200067695282418766054061385118614187339980761059448837814398620763229780389004313572569414223066581440653531492338239128274052240062179628001052590565320787249700507905090535237876526384027182017490942693622167999880278432946151522120370274459413388687877985695602899244300244223701526811796172900219500515335782387417179276405403918377788026341484679358227746224365956600654148355694705458186282446185787497011209872992310687074113452669679972170168003840025160918352860538252139955527473022441004010246797460982924996368486061885508246467461222357034397653485300021224160689229364399396759767433980129277977721466197627330440922568207681590433440668275805843517979927677637909548236950170190963712518821153887397605819427886484965279657507607968089264471000372566286410572549032285588451084490636805788666991572471119942033277376494934959748733096963089141676880193768485845128749452956014943991548180459354364400109397131758518973540100900640121554006609386156517108406030825915432 j.val
  caps := ![cap_relativeHlawka330Band3Box0690_0,cap_relativeHlawka330Band3Box0690_1,cap_relativeHlawka330Band3Box0690_2,cap_relativeHlawka330Band3Box0690_3,cap_relativeHlawka330Band3Box0690_4,cap_relativeHlawka330Band3Box0690_5,cap_relativeHlawka330Band3Box0690_6,cap_relativeHlawka330Band3Box0690_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0690_0 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3994391608197444362655240766133440958107368439168151114010261764624648088999461199236368960279695775228993465044116461826150119287646384811910425340139695675416784741410795428989375698087856285317347272622278098363309800396284701384533357692588288 (-2359652466094474823150421/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_1 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3989899762787369834534141450887614895300808901085209363686849242942789494280240120532979807594592654075956680696475245800078764962810131665572474573124488016660505192627410910282511476296663155079549551136190173668405247827691332296148481713770752 (-11784994817193789375131127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_2 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3989870590224226148231100569743577295199552456272661632329941577713809086468950164822792037534430384087440866193236237290207068082563717408561075680112466536775940335814955253642328939931609845066329684411195398362335631861579564547284942534611200 (-2356981725069720687896807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_3 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3994007051302573168908269384487597731447510920502663046088092694497709548441573878332191162373784370157204613364455077014442170652593691210479992741410933508849815923505630664423914136485127854454937182251767027631320934676816061463738984811671680 (-11797126461403158091031127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_4 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3988929384358866548906450496030263098989795937098826540652535120078510487674550016068697366244666755710456680728140503415587435626337098921802645680659699357969922226311267600191364538242027528739918157056873131361142338866524441057225750910505088 (-5891064245186719602839511/1282250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_5 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3992470725149078354999738117151862744758322802471497056985855390668305795256212167372393122783783049613061631176254036930490448789915247319959130774221286489802290763206549074333401861226518154255502974701657384677584546737426431449683102588342531 (-1179258862359142863716807/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_6 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3994576489316368327404704934054180585865117849151411945207157827705962840748523472520950523935700174428280966267161251383919439884002153351288851902483609092305264725604426178191689980373352862632402109813714435564713937322882558469217356064362755 (-5899404143617128218525979/1282250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_7 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3994264733594700017501306717094864071519580204498665433218525182395230723457630843933228217485484650723076639697047497529110477835413747066723813069779980805933189800519934490522226784638824092111546405969419289648108064391471339429304557189759106 (-2359577501041512155006807/512900000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_8 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3990289216505340785796486272503692179513608265847776617416990729020037779568610206263074393591285969436801641641662478303800928363690403793999176184051190911415231996885868389653929206529705276502631589708034647457776288070558254795102644332720258 (-2946536279652707914148403/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_9 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3991820359319490161124320083970731674841560164370158990619137408820904229466138422191859116869358649732820168832432388057153571959737595325060224246463436641984825274584342068196417418111997535548638237897266428760856509246306075540780208184008834 (-471626705671414910149083/102580000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0690_10 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3992763570798566695789998294619239816344155700910473534828344781130171271529595658452158159250089713731831471078543849968774934501974189503427264719456068973210948208816296641445971964653249762012511731593510512681561179058368317148578950731346050 (-11793453715195126182717923/2564500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0690 : ChartTree 53 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0690_0)
              (.leaf leaf_relativeHlawka330Band3Box0690_1))
            (.leaf leaf_relativeHlawka330Band3Box0690_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0690_3)
            (.leaf leaf_relativeHlawka330Band3Box0690_4)))
        (.leaf leaf_relativeHlawka330Band3Box0690_5))
      (.leaf leaf_relativeHlawka330Band3Box0690_6))
    (.split 1 false
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0690_7)
          (.leaf leaf_relativeHlawka330Band3Box0690_8))
        (.leaf leaf_relativeHlawka330Band3Box0690_9))
      (.leaf leaf_relativeHlawka330Band3Box0690_10))

private theorem support_relativeHlawka330Band3Box0690 : ∀ j, ((model_relativeHlawka330Band3Box0690.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0690_0_valid : leaf_relativeHlawka330Band3Box0690_0.Valid model_relativeHlawka330Band3Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0690_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_1_valid : leaf_relativeHlawka330Band3Box0690_1.Valid model_relativeHlawka330Band3Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0690_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_2_valid : leaf_relativeHlawka330Band3Box0690_2.Valid model_relativeHlawka330Band3Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0690_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_3_valid : leaf_relativeHlawka330Band3Box0690_3.Valid model_relativeHlawka330Band3Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0690_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_4_valid : leaf_relativeHlawka330Band3Box0690_4.Valid model_relativeHlawka330Band3Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0690_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_5_valid : leaf_relativeHlawka330Band3Box0690_5.Valid model_relativeHlawka330Band3Box0690 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0690_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_6_valid : leaf_relativeHlawka330Band3Box0690_6.Valid model_relativeHlawka330Band3Box0690 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0690_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_7_valid : leaf_relativeHlawka330Band3Box0690_7.Valid model_relativeHlawka330Band3Box0690 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0690_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_8_valid : leaf_relativeHlawka330Band3Box0690_8.Valid model_relativeHlawka330Band3Box0690 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0690_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_9_valid : leaf_relativeHlawka330Band3Box0690_9.Valid model_relativeHlawka330Band3Box0690 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0690_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0690_10_valid : leaf_relativeHlawka330Band3Box0690_10.Valid model_relativeHlawka330Band3Box0690 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0690) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0690_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0690 : tree_relativeHlawka330Band3Box0690.Valid model_relativeHlawka330Band3Box0690 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0690_0_valid,leaf_relativeHlawka330Band3Box0690_1_valid⟩,leaf_relativeHlawka330Band3Box0690_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0690_3_valid,leaf_relativeHlawka330Band3Box0690_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0690_5_valid⟩,leaf_relativeHlawka330Band3Box0690_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0690_7_valid,leaf_relativeHlawka330Band3Box0690_8_valid⟩,leaf_relativeHlawka330Band3Box0690_9_valid⟩,leaf_relativeHlawka330Band3Box0690_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0690 (p : ℝ) (hpa : (223/64 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0690.orders model_relativeHlawka330Band3Box0690.signs := by
    simpa only [model_relativeHlawka330Band3Box0690,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0690.orders model_relativeHlawka330Band3Box0690.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0690.orders model_relativeHlawka330Band3Box0690.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0690.caps j).Valid (223/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0690_0_valid
    · exact cap_relativeHlawka330Band3Box0690_1_valid
    · exact cap_relativeHlawka330Band3Box0690_2_valid
    · exact cap_relativeHlawka330Band3Box0690_3_valid
    · exact cap_relativeHlawka330Band3Box0690_4_valid
    · exact cap_relativeHlawka330Band3Box0690_5_valid
    · exact cap_relativeHlawka330Band3Box0690_6_valid
    · exact cap_relativeHlawka330Band3Box0690_7_valid
  have hExtra : model_relativeHlawka330Band3Box0690.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0690.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0690,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0690.signs i (model_relativeHlawka330Band3Box0690.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0690 p (223/64 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0690,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0690 valid_relativeHlawka330Band3Box0690
private def cap_relativeHlawka330Band3Box0691_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000971/2000000000000:ℚ),(29267/100000000:ℚ),(81869/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0691_0_valid : cap_relativeHlawka330Band3Box0691_0.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0691_0) (p:=(223/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0691_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998319106863/10000000000000:ℚ),(29821/10000000:ℚ),(163731/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0691_2_valid : cap_relativeHlawka330Band3Box0691_2.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0691_2) (p:=(223/64:ℚ)) (caps:=![⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0691_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9998319106863/10000000000000:ℚ),(29821/10000000:ℚ),(14633/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0691_3_valid : cap_relativeHlawka330Band3Box0691_3.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0691_3) (p:=(223/64:ℚ)) (caps:=![⟨(127474827/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0691_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998319190621/5000000000000:ℚ),(74549/25000000:ℚ),(74549/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0691_4_valid : cap_relativeHlawka330Band3Box0691_4.Valid (223/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0691_4) (p:=(223/64:ℚ)) (caps:=![⟨(127474827/2000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(127474827/2000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(127474827/2000000000000:ℚ)⟩,⟨(7133387667/10000000000000:ℚ),(7133387667/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0691 : ChartReplay 128 111 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n128 (by decide) (279/199:ℚ) 242062474087794992352145151316262307967903767038145165446372218945065004473676268474943660695773167960459710889057020143130637974013268421909405290327815863090494952759799707793107556970429785064444884067644713547210825675138562016816816080581058677879934632668359053919478826815951603176476533216800701052396329254165813765814166779178622202954167192244367947269929216927491517285629448306856919352350969140690380473421234081060146440548072287057219167065334681168504688145364832917588936534289129208390218701113871687711875184145253887104790377203826549051211338686551194038658248798305930866239403408472560177464027665813854725841949860110693103380068638008490118352808729661748155257096235794537896876456505255935352980296963740430518032901870856785203506403019665883616598708386779686643593303389167148776118337226416496658640405103931501402813243611053457166819065985612794329304875210119788528300622325274473606801993862671577095695102368908695123634504739286553320693526348759869086010807689384529688354086179387108191663942508850622351796394836671098796781198838069262319351924764540169475298223183489249475563437704679471964876280811766563221835323463243730570793265805394104235165192668382405828829343420495249068998862869316530343198646490567263075991149177008341479077325428290064716399682510556748774189887695144073211175772190227257881797356799401027087567982812395949509047135955247263677846032844521159596665414314165620531754770446127700038215392504872086549833284567151170009570285291260277629690104576299355043693493566074531443838715940086472481268400196558726991879692412996048031058004224637517499764592009332057305341271929557141514309064952749444086513162276680447837466214173708573666356018118920925201062070356418225277754251743971684835523318823055361821883817047610839713378305371809087784985502287529623007748627914307626434795851203813984087357236539893763429453589790722593756341184035560867231241225220224622586053816594537496287936931215908692517192564897712717235381818218244289564386247565060424580944201150859585399678998119709091399966303036861760834320540783042366367350975289734028152851610566331127610336077880501988419597418388257846377414971041169534701206983133932168507384816539254871026420009940625544025276415391755616644457187773276042035857252108422837581506239922696183477468051364763955004979356198676918357216338281980116451563998900707523359091253829109137628949159504643217222970970952209519359053605600889827621260509889293999358574651597225829551212611548603553463499545499122441425926138773456598415368798037413954787553960509024248730088971900397378679909558609454562769685929552045870515039455322552901461378388039217629627821363335868800737863937641906865106448430102608310936902597359913957233450362793386942709794763485633345448576714474907617099744416459646911007761867031817052667028591181363325557344547695526 j.val
  caps := ![cap_relativeHlawka330Band3Box0691_0,cap_relativeHlawka330Band3Box0690_0,cap_relativeHlawka330Band3Box0691_2,cap_relativeHlawka330Band3Box0691_3,cap_relativeHlawka330Band3Box0691_4,cap_relativeHlawka330Band3Box0690_2,cap_relativeHlawka330Band3Box0690_1,cap_relativeHlawka330Band3Box0690_3,cap_relativeHlawka330Band3Box0690_6,cap_relativeHlawka330Band3Box0690_5,cap_relativeHlawka330Band3Box0690_4,cap_relativeHlawka330Band3Box0690_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0691_0 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994184847656161865592364102887393809502701066485404581428359328157910289655665167128796085140811933151208285233195577166706851861022894796650787998864127916271294165098709402241215052415022183836212032906839234966374926831282974075570262464147585 (-1179765167674277712111807/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_1 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3993424876339333734138497395510004379589630212887866781279584772190454581848831979432017560545408681201101320577462911783442759054166398127436419891019228195142445652057362299370030023011084853255591949491649444641298112752212076119144865915343106 (-11795406906141131205340641/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_2 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994266322457513566816644734057170822081581760645552041557367931646599989272736754703544722835757344829995528939280850843266132125903636021658599108710865460486668769598385057347774775546667509424353906664522363542394379576977477210539275675898114 (-11797892214134972089329177/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_3 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994125851356589738471059985213721755167460769056226071119187457132688390829264728969873291121270140164017660159227925106736063340241753704980853990904139339156591385532686558992756572584089124977328330893850311063438571876633622536958123350143107 (-11797477253203280755117713/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_4 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994511033377814485247272952583395922267432957355719494892233873792361835763650210042939029894830910252433400445088679229490540107190688104888482716386125182414417146761628289499913687391984960134944444429331236322074335173621551906516527564853508 (-1474826888085745381443357/320562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_5 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3990922703923395780226657631612760647068495076844687263984248652869892885612114955211949130942420744676002700778501348203339669105252565573373726647620514391026175211821908080336774347565453226063567699444652824565563600684558700195006672944632065 (-11788016265790565899631127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_6 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3993901717512078705931141979743760174284665630137863540080563929909712285749220085456936040803709409644313180707042205408696212916315463472921635256589701388563524459455997005745390180234258637527774333025112533258816627171977011062904860805566721 (-11796815568352514058431127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_7 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3990818073400047852127555080453520137077190824423354448481495663603254236403369849340253010399327712588726003396417157530171392312671396246108874460041818897424305254496113634413189823166420354250235292160767629295959210284346255780661663170171137 (-11787707267337585980560149/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_8 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994087301898149752293730877152881518449100068138353133054723254638030760984148026228785104231371398653562171671263150494764516588750319789090009799725073855536437868745918711484748003191741479929296723598681737343901902991062834274366539615195264 (-11797363440256428582581127/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_9 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3993597671682098424325489527394642603035330659258224339955974593965012411843234770554532499484589813676531429917600114037138555464608370809993641086463564834648227320373769259984667140792966764561379500032640057384003266101873026034266988117807232 (-11795917230695728041736943/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_10 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3992339813271970330932585191536267584406760320844962144444305420618327002336928682808666726152223035998881935992889033114900867990882414202462091944865475683304018902768345676955647738041531773028892593660736919532076430650081101879118442669412614 (-5896100928477230459163057/1282250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_11 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994073392836793693300698540641051179367925294820075454074818725779374497476062232376711270267126090497348319784023036856707390226565490389774992846548470354387889336059838237811491964843076251152526246552924721322581131635878972015014756380446977 (-1179732238871738581131459/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_12 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994059640057025743818024234203461663380983400077473923280704567186295861333806452504818011345344540566333824219574890336354763536310467892378028302525666079826956593142288211486231329899204476077137638549488639730840121471541384348797813343260934 (-11797281695758711147013057/2564500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_13 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3993543858721870016894263990741959391690717185753949767272734169021426013534807662543796144321566933291924137326478296657751863811582732470119528936094363916809875776802160648201548082177727503677270429082864185263110699489880179190140241283608706 (-1179575837630969219361459/256450000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_14 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3989713735603464911524953800211663978868747366547305747046455220152494697520684028417016623622367878640664996066549005571082722839922448639955448307227045384441599032587362760008959994423470742439489826734073830834804699941667684291756563616886914 (-5892222574261119740062771/1282250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_15 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3994038776464992424177598333034687823231711284354989654251450284515100054648209761774459987040445593464731549435332409044658176819140203608990558055005176717424027036081115459718117574748291791363932578834877451747296093869173008745152465524797570 (-2949305034585304784460903/641125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_16 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3992633909174164354308487336506011523594018319892318713157046853139374609481874151014988869115859433983395283692193581475312108210830311203017678791050645794112734862731900808342113532708727202541785443858157217653366343835460108257032315612422274 (-471722825104292463907083/102580000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0691_17 : ReplayLeaf 111 12 := (decodeReplayLeaf 16 3993989000779128231191867146059572224982561608549055162106136219815520444911705638359755122105208121553007613918555577883906111940999068524161741154934212746397083781122044005590111106112209901734253374031325206695277477730777281655826382403539211 (-5898536600396012594169663/1282250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0691 : ChartTree 111 12 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0691_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0691_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0691_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0691_3)
                      (.leaf leaf_relativeHlawka330Band3Box0691_4)))))
              (.leaf leaf_relativeHlawka330Band3Box0691_5))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0691_6)
              (.leaf leaf_relativeHlawka330Band3Box0691_7)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0691_8)
              (.leaf leaf_relativeHlawka330Band3Box0691_9))
            (.leaf leaf_relativeHlawka330Band3Box0691_10)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0691_11)
          (.leaf leaf_relativeHlawka330Band3Box0691_12)))
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0691_13)
            (.leaf leaf_relativeHlawka330Band3Box0691_14))
          (.leaf leaf_relativeHlawka330Band3Box0691_15))
        (.leaf leaf_relativeHlawka330Band3Box0691_16)))
    (.leaf leaf_relativeHlawka330Band3Box0691_17)

private def supportIndex_relativeHlawka330Band3Box0691 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0691_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0691.support (supportIndex_relativeHlawka330Band3Box0691 0 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0691_through111 : ∀ j : Fin 47, ((model_relativeHlawka330Band3Box0691.support (supportIndex_relativeHlawka330Band3Box0691 64 (by decide) j)).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0691 : ∀ j, ((model_relativeHlawka330Band3Box0691.support j).witness).Valid supportGridRelative279d80n128 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0691 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0691_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0691 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0691_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0691_0_valid : leaf_relativeHlawka330Band3Box0691_0.Valid model_relativeHlawka330Band3Box0691 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0691_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_1_valid : leaf_relativeHlawka330Band3Box0691_1.Valid model_relativeHlawka330Band3Box0691 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0691_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_2_valid : leaf_relativeHlawka330Band3Box0691_2.Valid model_relativeHlawka330Band3Box0691 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0691_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_3_valid : leaf_relativeHlawka330Band3Box0691_3.Valid model_relativeHlawka330Band3Box0691 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0691_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_4_valid : leaf_relativeHlawka330Band3Box0691_4.Valid model_relativeHlawka330Band3Box0691 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0691_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_5_valid : leaf_relativeHlawka330Band3Box0691_5.Valid model_relativeHlawka330Band3Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0691_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_6_valid : leaf_relativeHlawka330Band3Box0691_6.Valid model_relativeHlawka330Band3Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0691_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_7_valid : leaf_relativeHlawka330Band3Box0691_7.Valid model_relativeHlawka330Band3Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0691_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_8_valid : leaf_relativeHlawka330Band3Box0691_8.Valid model_relativeHlawka330Band3Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0691_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_9_valid : leaf_relativeHlawka330Band3Box0691_9.Valid model_relativeHlawka330Band3Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0691_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_10_valid : leaf_relativeHlawka330Band3Box0691_10.Valid model_relativeHlawka330Band3Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0691_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_11_valid : leaf_relativeHlawka330Band3Box0691_11.Valid model_relativeHlawka330Band3Box0691 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0691_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_12_valid : leaf_relativeHlawka330Band3Box0691_12.Valid model_relativeHlawka330Band3Box0691 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0691_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_13_valid : leaf_relativeHlawka330Band3Box0691_13.Valid model_relativeHlawka330Band3Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0691_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_14_valid : leaf_relativeHlawka330Band3Box0691_14.Valid model_relativeHlawka330Band3Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0691_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_15_valid : leaf_relativeHlawka330Band3Box0691_15.Valid model_relativeHlawka330Band3Box0691 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0691_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_16_valid : leaf_relativeHlawka330Band3Box0691_16.Valid model_relativeHlawka330Band3Box0691 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0691_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0691_17_valid : leaf_relativeHlawka330Band3Box0691_17.Valid model_relativeHlawka330Band3Box0691 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0691) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0691_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0691 : tree_relativeHlawka330Band3Box0691.Valid model_relativeHlawka330Band3Box0691 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0691_0_valid,⟨leaf_relativeHlawka330Band3Box0691_1_valid,⟨leaf_relativeHlawka330Band3Box0691_2_valid,⟨leaf_relativeHlawka330Band3Box0691_3_valid,leaf_relativeHlawka330Band3Box0691_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0691_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0691_6_valid,leaf_relativeHlawka330Band3Box0691_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0691_8_valid,leaf_relativeHlawka330Band3Box0691_9_valid⟩,leaf_relativeHlawka330Band3Box0691_10_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0691_11_valid,leaf_relativeHlawka330Band3Box0691_12_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0691_13_valid,leaf_relativeHlawka330Band3Box0691_14_valid⟩,leaf_relativeHlawka330Band3Box0691_15_valid⟩,leaf_relativeHlawka330Band3Box0691_16_valid⟩⟩,leaf_relativeHlawka330Band3Box0691_17_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0691 (p : ℝ) (hpa : (223/64 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0691.orders model_relativeHlawka330Band3Box0691.signs := by
    simpa only [model_relativeHlawka330Band3Box0691,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0691.orders model_relativeHlawka330Band3Box0691.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0691.orders model_relativeHlawka330Band3Box0691.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0691.caps j).Valid (223/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0691_0_valid
    · exact cap_relativeHlawka330Band3Box0690_0_valid
    · exact cap_relativeHlawka330Band3Box0691_2_valid
    · exact cap_relativeHlawka330Band3Box0691_3_valid
    · exact cap_relativeHlawka330Band3Box0691_4_valid
    · exact cap_relativeHlawka330Band3Box0690_2_valid
    · exact cap_relativeHlawka330Band3Box0690_1_valid
    · exact cap_relativeHlawka330Band3Box0690_3_valid
    · exact cap_relativeHlawka330Band3Box0690_6_valid
    · exact cap_relativeHlawka330Band3Box0690_5_valid
    · exact cap_relativeHlawka330Band3Box0690_4_valid
    · exact cap_relativeHlawka330Band3Box0690_7_valid
  have hExtra : model_relativeHlawka330Band3Box0691.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0691.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0691,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0691.signs i (model_relativeHlawka330Band3Box0691.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0691 p (223/64 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n128,support_relativeHlawka330Band3Box0691,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0691 valid_relativeHlawka330Band3Box0691
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (223/64 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1949234537/1538700000 : ℝ) (2694759153/1282250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0690 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0691 p ha hb X h he ht

#print axioms solution
