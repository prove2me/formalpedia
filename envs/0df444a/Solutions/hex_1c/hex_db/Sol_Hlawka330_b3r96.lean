-- Prove2me | solution 1 for Hlawka330.b3r96
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:22:03.728122+00:00
-- url     : https://prove2.me/submissions/ae4be2c4-18ca-436b-8c8d-9b9bcf909c2c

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

def gridExponentsRelative2239d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219471106604, 10219471106607), (10440297861611, 10440297861614), (10662467907695, 10662467907698),
  (10885969183507, 10885969183510), (11110789912320, 11110789912323), (11336918591272, 11336918591275), (11564343981164, 11564343981167),
  (11793055096778, 11793055096781), (12023041197679, 12023041197682), (12254291779474, 12254291779477), (12486796565492, 12486796565495),
  (12720545498872, 12720545498875), (12955528735020, 12955528735023), (13191736634427, 13191736634430), (13429159755809, 13429159755812),
  (13667788849573, 13667788849576), (13907614851565, 13907614851568), (14148628877109, 14148628877112), (14390822215295, 14390822215298),
  (14634186323532, 14634186323535), (14878712822316, 14878712822319), (15124393490235, 15124393490238), (15371220259178, 15371220259181),
  (15619185209741, 15619185209744), (15868280566827, 15868280566830), (16118498695416, 16118498695419), (16369832096512, 16369832096515),
  (16622273403250, 16622273403253), (16875815377149, 16875815377152), (17130450904518, 17130450904521), (17386172992999, 17386172993002),
  (17642974768235, 17642974768238), (17900849470670, 17900849470673), (18159790452465, 18159790452468), (18419791174528, 18419791174531),
  (18680845203654, 18680845203657), (18942946209763, 18942946209766), (19206087963243, 19206087963246), (19470264332384, 19470264332387),
  (19735469280899, 19735469280902), (20001696865537, 20001696865540), (20268941233776, 20268941233779), (20537196621587, 20537196621590),
  (20806457351288, 20806457351291), (21076717829456, 21076717829459), (21347972544915, 21347972544918), (21620216066788, 21620216066791),
  (21893443042615, 21893443042618), (22167648196527, 22167648196530), (22442826327481, 22442826327484), (22718972307552, 22718972307555),
  (22996081080275, 22996081080278), (23274147659043, 23274147659046), (23553167125549, 23553167125552), (23833134628281, 23833134628284),
  (24114045381061, 24114045381064), (24395894661624, 24395894661627), (24678677810243, 24678677810246), (24962390228398, 24962390228401),
  (25247027377476, 25247027377479), (25532584777513, 25532584777516), (25819058005976, 25819058005979), (26106442696571, 26106442696574),
  (26394734538095, 26394734538098)
]

def supportGridRelative2239d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2239d640n64[i.val]!⟩

theorem supportGridValidRelative2239d640n64 : supportGridRelative2239d640n64.Valid (2239/1599:ℚ) (2239/1599:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1119/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219229415893/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1498926875387/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219229415893/1000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219229415893/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1119/320:ℚ)) ⟨1219229415893, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13691221034317/10000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13691221034317/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1119/320:ℚ)) ⟨13691221034317, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1119/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3271732387/2573700000:ℚ),(4495495803/2144750000:ℚ),(727283/1000000:ℚ),(219229415893/1000000000000:ℚ),(1498926875387/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0960_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(19871/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_0_valid : cap_relativeHlawka330Band3Box0960_0.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_0) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000149/2000000000000:ℚ),(28169/100000000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_1_valid : cap_relativeHlawka330Band3Box0960_1.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_1) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(289767/100000000:ℚ),(158961/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_2_valid : cap_relativeHlawka330Band3Box0960_2.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_2) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(289767/100000000:ℚ),(3521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_3_valid : cap_relativeHlawka330Band3Box0960_3.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_3) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1599476829/1600000000:ℚ),(144877/50000000:ℚ),(144877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_4_valid : cap_relativeHlawka330Band3Box0960_4.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_4) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996319679787/2000000000000:ℚ),(203887/12500000:ℚ),(158889/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_5_valid : cap_relativeHlawka330Band3Box0960_5.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_5) (p:=(1119/320:ℚ)) (caps:=![⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981598398329/10000000000000:ℚ),(89459/10000000:ℚ),(203887/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_6_valid : cap_relativeHlawka330Band3Box0960_6.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_6) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_7_valid : cap_relativeHlawka330Band3Box0960_7.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_7) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0960_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(111879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0960_8_valid : cap_relativeHlawka330Band3Box0960_8.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0960_8) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0960 : ChartReplay 64 160 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2239d640n64 (by decide) (2239/1599:ℚ) 80323001232271222589818906348714959341320723624339133043298599061387507826671299027210551195019459052569940340689189805692107846265314628048825596349754547177921057050561666900965448698018534406752507058478249904260120947823738639656355695969617952275733960223162460852937502942356326758533982185734932455283473329238166991241181387861819378837590865695333078818041586520318454832926508778054321034213387142637216592987640941991555115558520314768733482769898003765731971140916781829985444189600925422805151435889358625298382868276020926237106537468095794159287189472874979655309431686505526797013328581295047148528003705407715642214756159101577458261938634357269714688703992505865512574008023155567613554543363273672750679148417635356184509335970432083632175763527361457760987187658783196672585272268511181965376841717956995771424561062188255880848085460923579513747921034208166540964409023976720107132865518688938208521224799728217102671121072080820297031994690748112057121084698858997656951043011141525806409383198571484939860706751104847843807940042449186953503303589159472342985536642708139632024626096575306109902700013958139677962425580816530787147933930727696698644411917980792306006748687857992316113369078831193593751722235210816818776133357185919414658705391813484222857119242213643989516652353789601600083393944081387215934809501874677401364195842020162145788625616228859985908585174097758147221621631093950353275545175706532214227442557462154327127691410363831110551595109361423020661415676286214909286013625005316891136581151589453192525608064370471218316314811834959983348337196602317129318009834894326228675339324165694988944357790356614903591601832924104290072157823877422839733468249016035519549517901405781663062406187952719899012391524831433203212945858309377895748640323209733866197192524646541655217856743443070927417941613066599357537439394964137052541850993801018195202309715854251485471679559320001868585317803891702257588448004483569846834431819677389712869217800547508784874371380624516968308807936124648401516641160186310134281593326165025905793103086878305579945839060040336697325562344953008650417364428711575148695681118826915980919667323181481314193814706437675789075863826413678689933178422047291949984601579692502781845890502866669349465687311081355252922519848571718234863354363803137658926950177137836863180739936120783164724351105465627053670637013021475296816036844931376833810937821273525013401824056301201256877507184002493689986163783481742916828176828081469575878759327618599416786483805240356711680796064824006258099344224201976750694384587918153966403772256725291425547311093335961083455123550537586124030396368589266762669657758889197475337080282995562503722246890357428224293358165863708366164047879451301044674532538363992692025309497582785722781152775145311053845770773666711745869041418398665311708059137327988730562409705774133787226812565758764962130619731742250125574907970978455481785806563612551396464249961044331528792965494379940251729310197000795687107412870124318779856717067189722622634580881189208047030561036011142386663900265333590011801474111331923050028618165810510094612909340332856666131365448218363213456311429230298053060701167546369154817657459229921941784168873802091788191913088653509107392831521178461308652725510356704106966819761217034872769686281077670927801688095378057650208752157191371514055706815678571532894987606298133125680390612335613924667299711940168040970069908188113438555366340528356264537766037340975821678694885759614095046266300335008927021929792844288930079694007282316014879266352086850720420695811779007018516141865609180505589064996326915572966950957351919794093718257417331372682155763906705775979594755961094222027478052127689819626279445152889900941771773312052225257397048019609437066323434522582103480063168989990573293245532058121252597419311833273203794384266374471216004074742993765096184570812745713596408394791964404946453456342454399979172047606969984810273482540685433894322217400543908553308345220359453432291750178756194749847795263999554339106645779686071563447261222984716953993968446353621942316407503321421364207052942879933633839 j.val
  caps := ![cap_relativeHlawka330Band3Box0960_0,cap_relativeHlawka330Band3Box0960_1,cap_relativeHlawka330Band3Box0960_2,cap_relativeHlawka330Band3Box0960_3,cap_relativeHlawka330Band3Box0960_4,cap_relativeHlawka330Band3Box0960_5,cap_relativeHlawka330Band3Box0960_6,cap_relativeHlawka330Band3Box0960_7,cap_relativeHlawka330Band3Box0960_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0960_0 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4015740741079397701731733150118861854263450340398030039263373100142389675262512102046832539506328236651404579246325816686284779964461002050443803249753873511101977702121704346017944465462539758777404833063166294038863771472753987519424367095521536 (-1239986794136794705490043/268093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_1 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4015361706133978293558958737280289552476455493271197841823355631302991801245955649900001681889689570726338708434135734136069091508541386342455988976160563527178316939791657335168398891953684584186083967462124517391237650351120836574786342912073984 (-991895807848264248209501/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_2 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016785848154025866148133107775234728017394038893865404954299802179769817182515054745949863522448775702204268694440156837357182565047920339466500280882802778268109271633252600008570977449343753636859830541835916825025097891547675846576160407818369 (-992247605001120133192001/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_3 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016948120536513827646974166130509872247619757047686092122286017898371416879929231579316800348601979423222225332153557091878621838096644662260179050948633812519583369149998949317495410886777469330028666432945807053167596521003132411056631158538371 (-1984575392398560648929249/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_4 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017236876817774715303216060028988101449304251641218733091268887615558202518311590407225526743189067624037160596437100143849934260033796350047954541201085335190921764113807325151840617398482607508716626239510993910969748954332973466762757228798212 (-496179527302847020233813/107237500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_5 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017531233189282445128020058503224597137065102338380839512484888825567304322094163000279974745652545736554913115968602693034229158031904310593819054796590652523946650989210141033752577448796220232715326058407636522072252172105028955094658403606788 (-1984863466809279666838251/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_6 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017562541600799814071826036204336773615442898826629735827832068481473091429750189773879069090067620059218261066885186378959891949561013530186818304317241086268182078710760809838467632476529281825342075432812809462874018094319478531665078097617152 (-9924394613033393512645263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_7 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017566110030398142660338435834910449674628990709585203394471484962940661492081213792525293063052395313643536294748067664800031620973385946795955259885075973526504626349823682709064955723243357514603687364459818453274313980877104500051785513509120 (-9924403407746188361695263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_8 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017481509597281260895867964863806883707218756664865700663252413200301549271351542578932901853466657455658341728326543741173182834881542965389594443721716712430599286001324664363784991197021206101248603850895052566607491585058196409679101985890560 (-9924194339044904365905729/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_9 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016823251547485926599393255740620354960642413513301669879084117552422543098104398180387097396474993394985381398344622185823812757911211197409316657873579949440463746278955565324329371810466358111246134829032237528047360636615729772428485161955456 (-9922568358062411236120263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_10 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016610890915956950790663278081488640022270443575634226006776445004993532149748708413258180983546456796786733761619532667887557431786456719255585278035084924933378358554211033115326077125181103619487978746459047258267731620026659083515815094403200 (-9922043703976987355205729/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_11 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016423821854797326870301403496081450047126505357284758868726964937120135048174712684579393920294120376825040574907204254961417979120679944386133810669031143848852856786780601765492378323302001590489569308598762106323028645665117667493949446004864 (-992158163341376562511913/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_12 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016429682414357465090907635452689644759012399937714385727644638471271186804287522690303702603980378234418413823080597260861719419197991897487500943128022954034336110641267285961011804338399077090973394158847527004297558764823671075243660026630272 (-1984319244068279783518239/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_13 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016782462052947181465428536435205970668916120178043750724672842141009858122672069839903941607421249615362877022086587576850296103124556568936389028909839327735907661370579998624673570311888403431561998061529648286713131056519903773778491986796674 (-9922467593744078957641269/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_14 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016509490212100982900581337625075370290759357983051200138973225287542790325738199389445323221909894060428008095738146048112830286547369037455582360199920265910984224865558121895068481505199459508775509351914472422661844315589760792249158669238402 (-1984358666037554948350347/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_15 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016495997901646464198050293099724402469512235977212247691607170579887288672739538508693866329964382945655614173006709836710420993026054801732342812497690671952545213611546240536454249276769361753593036096829577669699134053682574383285021448204418 (-992176013377231865090467/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_16 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016470133298787797537742420637128075603158502778123546214438188071923269381458879810178629058835465184826431921840308103355327458826728016415750560528427310657648813601785440568160216365748183230020448607210257175587908579252767107861536779980930 (-9921696132245112746593071/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_17 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016290930410904535879167921147787981699278482922380310533284963081340475428426996063247056494277770419288646482064529944529168201745604213233955087024215702840042240778994051273604301079036309273287292871806544178115649191160414573976282784407808 (-9921253448475289422241269/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_18 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4016326849129275262465007082692267241242450986167860491092138535078682009614949967686825534617162169877826332704321832976885028103170723283302828552771485297759355362152629931530306109890400587539733763696867818295841557294936583388084462192763141 (-1984268441209445037955347/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_19 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4014702380159996367576459733534821738340887861091498210455734117049381860711881151948731116150023762413262841013817741405627184631206868474270700343699276167997954874173204302407831774836834814450533399902637437878087889516557193418050665838780546 (-991732936901491458147967/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_20 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4017220910048840089533160064068182466617270948985115883473289616385507279262890951711823015612281147403989038958207869119719249036820609634842711922497983582352396239626589575125552813990282962300932200971736857789172107580952976831178136167457032 (-9923550784555190824368071/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0960_21 : ReplayLeaf 160 9 := (decodeReplayLeaf 16 4008931500184584184796044603694160542634707503891022981920148591016935164758591997331257660439491169246409237197483245006081744210294312441386326175297624912000675275609453705978024042939987772547568506656118455969655478232820375258447677452787976 (-9903073827888282906522741/2144750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0960 : ChartTree 160 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0960_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0960_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0960_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0960_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band3Box0960_4)
                        (.leaf leaf_relativeHlawka330Band3Box0960_5))))))
              (.leaf leaf_relativeHlawka330Band3Box0960_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0960_7)
              (.leaf leaf_relativeHlawka330Band3Box0960_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0960_9)
              (.leaf leaf_relativeHlawka330Band3Box0960_10))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0960_11)
              (.leaf leaf_relativeHlawka330Band3Box0960_12))))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0960_13)
            (.leaf leaf_relativeHlawka330Band3Box0960_14))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0960_15)
            (.leaf leaf_relativeHlawka330Band3Box0960_16))))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0960_17)
          (.leaf leaf_relativeHlawka330Band3Box0960_18))
        (.leaf leaf_relativeHlawka330Band3Box0960_19)))
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band3Box0960_20)
      (.leaf leaf_relativeHlawka330Band3Box0960_21))

private def supportIndex_relativeHlawka330Band3Box0960 {n : ℕ} (start : ℕ) (h : start+n≤160)
    (j : Fin n) : Fin 160 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0960_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0960.support (supportIndex_relativeHlawka330Band3Box0960 0 (by decide) j)).witness).Valid supportGridRelative2239d640n64 (2239/1599:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0960_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0960.support (supportIndex_relativeHlawka330Band3Box0960 64 (by decide) j)).witness).Valid supportGridRelative2239d640n64 (2239/1599:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0960_through160 : ∀ j : Fin 32, ((model_relativeHlawka330Band3Box0960.support (supportIndex_relativeHlawka330Band3Box0960 128 (by decide) j)).witness).Valid supportGridRelative2239d640n64 (2239/1599:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0960 : ∀ j, ((model_relativeHlawka330Band3Box0960.support j).witness).Valid supportGridRelative2239d640n64 (2239/1599:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0960 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0960_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0960 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0960_through128 a
    rwa [hEq] at hValid
  by_cases ht160 : j.val<160
  · let a : Fin 32 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0960 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0960_through160 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0960_0_valid : leaf_relativeHlawka330Band3Box0960_0.Valid model_relativeHlawka330Band3Box0960 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0960_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_1_valid : leaf_relativeHlawka330Band3Box0960_1.Valid model_relativeHlawka330Band3Box0960 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0960_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_2_valid : leaf_relativeHlawka330Band3Box0960_2.Valid model_relativeHlawka330Band3Box0960 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0960_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_3_valid : leaf_relativeHlawka330Band3Box0960_3.Valid model_relativeHlawka330Band3Box0960 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0960_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_4_valid : leaf_relativeHlawka330Band3Box0960_4.Valid model_relativeHlawka330Band3Box0960 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0960_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_5_valid : leaf_relativeHlawka330Band3Box0960_5.Valid model_relativeHlawka330Band3Box0960 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0960_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_6_valid : leaf_relativeHlawka330Band3Box0960_6.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0960_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_7_valid : leaf_relativeHlawka330Band3Box0960_7.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0960_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_8_valid : leaf_relativeHlawka330Band3Box0960_8.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0960_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_9_valid : leaf_relativeHlawka330Band3Box0960_9.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0960_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_10_valid : leaf_relativeHlawka330Band3Box0960_10.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0960_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_11_valid : leaf_relativeHlawka330Band3Box0960_11.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0960_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_12_valid : leaf_relativeHlawka330Band3Box0960_12.Valid model_relativeHlawka330Band3Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0960_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_13_valid : leaf_relativeHlawka330Band3Box0960_13.Valid model_relativeHlawka330Band3Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0960_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_14_valid : leaf_relativeHlawka330Band3Box0960_14.Valid model_relativeHlawka330Band3Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0960_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_15_valid : leaf_relativeHlawka330Band3Box0960_15.Valid model_relativeHlawka330Band3Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0960_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_16_valid : leaf_relativeHlawka330Band3Box0960_16.Valid model_relativeHlawka330Band3Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0960_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_17_valid : leaf_relativeHlawka330Band3Box0960_17.Valid model_relativeHlawka330Band3Box0960 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0960_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_18_valid : leaf_relativeHlawka330Band3Box0960_18.Valid model_relativeHlawka330Band3Box0960 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0960_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_19_valid : leaf_relativeHlawka330Band3Box0960_19.Valid model_relativeHlawka330Band3Box0960 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0960_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_20_valid : leaf_relativeHlawka330Band3Box0960_20.Valid model_relativeHlawka330Band3Box0960 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0960_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0960_21_valid : leaf_relativeHlawka330Band3Box0960_21.Valid model_relativeHlawka330Band3Box0960 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0960_21 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0960 : tree_relativeHlawka330Band3Box0960.Valid model_relativeHlawka330Band3Box0960 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0960_0_valid,⟨leaf_relativeHlawka330Band3Box0960_1_valid,⟨leaf_relativeHlawka330Band3Box0960_2_valid,⟨leaf_relativeHlawka330Band3Box0960_3_valid,⟨leaf_relativeHlawka330Band3Box0960_4_valid,leaf_relativeHlawka330Band3Box0960_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0960_6_valid⟩,⟨leaf_relativeHlawka330Band3Box0960_7_valid,leaf_relativeHlawka330Band3Box0960_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0960_9_valid,leaf_relativeHlawka330Band3Box0960_10_valid⟩,⟨leaf_relativeHlawka330Band3Box0960_11_valid,leaf_relativeHlawka330Band3Box0960_12_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0960_13_valid,leaf_relativeHlawka330Band3Box0960_14_valid⟩,⟨leaf_relativeHlawka330Band3Box0960_15_valid,leaf_relativeHlawka330Band3Box0960_16_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0960_17_valid,leaf_relativeHlawka330Band3Box0960_18_valid⟩,leaf_relativeHlawka330Band3Box0960_19_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0960_20_valid,leaf_relativeHlawka330Band3Box0960_21_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0960 (p : ℝ) (hpa : (1119/320 : ℝ)≤p) (hpb : p≤(2239/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0960.orders model_relativeHlawka330Band3Box0960.signs := by
    simpa only [model_relativeHlawka330Band3Box0960,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0960.orders model_relativeHlawka330Band3Box0960.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0960.orders model_relativeHlawka330Band3Box0960.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0960.caps j).Valid (1119/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0960_0_valid
    · exact cap_relativeHlawka330Band3Box0960_1_valid
    · exact cap_relativeHlawka330Band3Box0960_2_valid
    · exact cap_relativeHlawka330Band3Box0960_3_valid
    · exact cap_relativeHlawka330Band3Box0960_4_valid
    · exact cap_relativeHlawka330Band3Box0960_5_valid
    · exact cap_relativeHlawka330Band3Box0960_6_valid
    · exact cap_relativeHlawka330Band3Box0960_7_valid
    · exact cap_relativeHlawka330Band3Box0960_8_valid
  have hExtra : model_relativeHlawka330Band3Box0960.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0960.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0960,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0960.signs i (model_relativeHlawka330Band3Box0960.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0960 p (1119/320 : ℝ) (2239/640:ℚ) (2239/1599:ℚ) supportGridRelative2239d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2239d640n64,support_relativeHlawka330Band3Box0960,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0960 valid_relativeHlawka330Band3Box0960
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1119/320 : ℝ)≤p) (hb : p≤(2239/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0960 p ha hb X h he ht

#print axioms solution
