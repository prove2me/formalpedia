-- Prove2me | solution 1 for Hlawka330.b1r50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:46:30.785133+00:00
-- url     : https://prove2.me/submissions/746d696e-a4bf-4f22-bdde-c8d26f1ef472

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

def gridExponentsRelative541d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222592521713, 10222592521716), (10446627854559, 10446627854562), (10672093276729, 10672093276732),
  (10898976367410, 10898976367413), (11127264995328, 11127264995331), (11356947307883, 11356947307886), (11588011720853, 11588011720856),
  (11820446908601, 11820446908604), (12054241794788, 12054241794791), (12289385543533, 12289385543536), (12525867551004, 12525867551007),
  (12763677437411, 12763677437414), (13002805039380, 13002805039383), (13243240402681, 13243240402684), (13484973775287, 13484973775290),
  (13727995600757, 13727995600760), (13972296511907, 13972296511910), (14217867324766, 14217867324769), (14464699032798, 14464699032801),
  (14712782801370, 14712782801373), (14962109962458, 14962109962461), (15212672009579, 15212672009582), (15464460592928, 15464460592931),
  (15717467514726, 15717467514729), (15971684724745, 15971684724748), (16227104316027, 16227104316030), (16483718520761, 16483718520764),
  (16741519706330, 16741519706333), (17000500371514, 17000500371517), (17260653142832, 17260653142835), (17521970771028, 17521970771031),
  (17784446127693, 17784446127696), (18048072202006, 18048072202009), (18312842097602, 18312842097605), (18578749029550, 18578749029553),
  (18845786321443, 18845786321446), (19113947402593, 19113947402596), (19383225805324, 19383225805327), (19653615162359, 19653615162362),
  (19925109204305, 19925109204308), (20197701757213, 20197701757216), (20471386740231, 20471386740234), (20746158163334, 20746158163337),
  (21022010125129, 21022010125132), (21298936810734, 21298936810737), (21576932489722, 21576932489725), (21855991514144, 21855991514147),
  (22136108316601, 22136108316604), (22417277408387, 22417277408390), (22699493377691, 22699493377694), (22982750887852, 22982750887855),
  (23267044675667, 23267044675670), (23552369549759, 23552369549762), (23838720388988, 23838720388991), (24126092140910, 24126092140913),
  (24414479820290, 24414479820293), (24703878507649, 24703878507652), (24994283347864, 24994283347867), (25285689548802, 25285689548805),
  (25578092379995, 25578092379998), (25871487171360, 25871487171363), (26165869311945, 26165869311948), (26461234248718, 26461234248721),
  (26757577485389, 26757577485392)
]

def supportGridRelative541d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative541d160n64[i.val]!⟩

theorem supportGridValidRelative541d160n64 : supportGridRelative541d160n64.Valid (541/381:ℚ) (541/381:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0500_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_0_valid : cap_relativeHlawka330Band1Box0500_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_1_valid : cap_relativeHlawka330Band1Box0500_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_2_valid : cap_relativeHlawka330Band1Box0500_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_2) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_3_valid : cap_relativeHlawka330Band1Box0500_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_4_valid : cap_relativeHlawka330Band1Box0500_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_5_valid : cap_relativeHlawka330Band1Box0500_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_6_valid : cap_relativeHlawka330Band1Box0500_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_7_valid : cap_relativeHlawka330Band1Box0500_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_7) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0500_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0500_8_valid : cap_relativeHlawka330Band1Box0500_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0500_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0500 : ChartReplay 64 71 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 68974247648332624284851231404333883551163319114093029881461361704252699732051317108396423450477204024212142725854239179461851522397399524049629116513706039689587681820425426138442187985826191200115593112004602461654933741322937959939910615357378607593144953201268379614517930708293446119925340963826253996287761980124956529669878773598572120155022923442193158830272970629720692977022908827753668246375289014316625836132840407089461118058434591673759886072573537460188893359755109637720893393171597184960019440661594547498341993574977579635993208365796068475334648123083706607449932543911071427255017899942383979566428953722440809202728068741388621614803942788917679595262292625864205603086995241108523473561885647985873617439485520233141416009784498928105176181051169279896197451792337697972904814292385109255637971605209215816283807144076286975258060648347140595139732017009306380429717115815531990815198157089842404272614545605935872690963780283355648989740565305100905883314273503452364985024921254827191884566343243402404456775068545865639470305363183449974181732551586813594826218800836073496666207178876811197557661618642291455564395405726292796756051455892894271687581210205948693598963915110172984815263834370838470410972510501169495896904827621195454952357112557483935077169662940981870756069137288250122768145663297660842061927342731859651340879060947237039594151343061969842966978681663288073265682029991042356333975472835964295543956307025482816990259044337843276079435462783869355009347455964342361213754492153549610620614720527635112161387044700381680359973521783022170929510791561833722119688857758992608127590162886563430767846161605147841018973374007780600176509698427333285011687188939955393911139338414907959387333450566113706828125736717506484267816865475992936153803104517024949862357486114468685351193568281388931589 j.val
  caps := ![cap_relativeHlawka330Band1Box0500_0,cap_relativeHlawka330Band1Box0500_1,cap_relativeHlawka330Band1Box0500_2,cap_relativeHlawka330Band1Box0500_3,cap_relativeHlawka330Band1Box0500_4,cap_relativeHlawka330Band1Box0500_5,cap_relativeHlawka330Band1Box0500_6,cap_relativeHlawka330Band1Box0500_7,cap_relativeHlawka330Band1Box0500_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0500_0 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3783053917805073276428407888436575890434711905987770779134204166337367160866805042501909067480132425281768263333606506207591511805874518682095533457708504220070818532094023598978535246705731842410427511757454892947158672928259250364638983034974464 (-218949171131901365298227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_1 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3780186749739728966502160801827614628052751059481411550394263176311994150076004698324255850632385222594429931396754614099587752181835183239067100613081806942225416315885530013925880209246510691430990067705337104158708078375296295073424266025709824 (-437566459874184327436741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_2 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3772170650326427300598243362573786707337426129104012298598887667437770105640866817133637828274510607671309467403110467053899387332656218955950725495086195944151482292671067848186378031680666871305406917908953175381895681085336489748987298085539970 (-218319286065823941423227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_3 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3782716714231448234950025229336446494573307805631438294171167433171028535447003969457352247068577072364195021004141305844042422127068591687734673502794355277996602100062790579879340911844647622042877511335219181048803506926780255727972600860061957 (-87571861118903637525287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_4 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3781965546777425080819495214713479797132408187858086277090487869997176162007248286835903973095032402199515106304789974425141164834784539715107821552637760092740310836304214226639698938616087362781431883150047190661958839452150239956371505161908481 (-437772358798860049171489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_5 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3780997955370579044467764021135446489899509892561564504827048942619609751218560193433945180540384771746095428553219844210353149194636054138159379907980591492689971488431510777018253598839393651037683955399776932724402072059529828656145919011926273 (-17506414458308634591847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_6 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3782356954015249278107813730196882776762120972808170379921189355486658346907715865897598723167033889239618603664525669599528391721042186728136494490086116893768121437411585945913500346956271509407984993886108411819358937913139967274929893933400192 (-437817658875980029003801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_7 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3782616329357915365800229286235688603073245070935874846255477292665073311093545081601650561428250975850103475421801708905553254678221859547970230300107627208330021994893477357789210014858078170269796199742854838306514417445042288345053080550060289 (-437847685210980217906309/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_8 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3781918584160149964898374066121077332673520755328191313641263702973223577674137224220098952194467837340857728398476521475576596636707627639364127926540393880542583287753563863052691768079980364885094306150202635430073262216236001514967020797436032 (-218883457072116776956757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_9 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3783155813400625964647319685377770299638077515879608223275577253199571209456422420879399684833174324305135816891696996489458888475237717346931017598797732665558247096919100676121373609828885529663920876840260733829038594137322260563965045087535234 (-54738767002603854225401/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_10 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3782860753761970942656815176842118756562472302442910271415215416540459723203709328811243885550833771324402918182934160889720949369971086752875496581147888755727604000788269093609113543542845462940167181277378695076498830218373297415833985889022209 (-218937991774416439797791/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_11 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3781586485785074954265805932368412583933785541747896593020375333357334383778916415837284707316822898614976028484268574917202388652184120186461030639356060266528845868721214244371379127204679027488666727732256204641139299481188149775612585306574976 (-87545696062694438942111/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_12 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3783463740223382032945424141112720351570721217536911982983328961532423623305028342030628314999762205854176041901425243730951835908385319630406614268830615314776475158631520332701254858631475441479191479870270408234431149973260471252798958250438912 (-437945777257205831270689/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0500_13 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3783051521487386774475938361125770315963374968492007796943549406792232039641229586267568276369626166600894763469542582739307942982603796495042496137288439631229944962357067206040161908005880683015675697776425152398838388574793912957818224691163266 (-437898067672613894139943/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0500 : ChartTree 71 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0500_0)
          (.leaf leaf_relativeHlawka330Band1Box0500_1))
        (.leaf leaf_relativeHlawka330Band1Box0500_2))
      (.leaf leaf_relativeHlawka330Band1Box0500_3))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0500_4)
              (.leaf leaf_relativeHlawka330Band1Box0500_5))
            (.leaf leaf_relativeHlawka330Band1Box0500_6))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0500_7)
            (.leaf leaf_relativeHlawka330Band1Box0500_8)))
        (.leaf leaf_relativeHlawka330Band1Box0500_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0500_10)
            (.leaf leaf_relativeHlawka330Band1Box0500_11))
          (.leaf leaf_relativeHlawka330Band1Box0500_12))
        (.leaf leaf_relativeHlawka330Band1Box0500_13)))

private def supportIndex_relativeHlawka330Band1Box0500 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0500_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0500.support (supportIndex_relativeHlawka330Band1Box0500 0 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0500_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band1Box0500.support (supportIndex_relativeHlawka330Band1Box0500 64 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0500 : ∀ j, ((model_relativeHlawka330Band1Box0500.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0500 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0500_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0500 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0500_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0500_0_valid : leaf_relativeHlawka330Band1Box0500_0.Valid model_relativeHlawka330Band1Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0500_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_1_valid : leaf_relativeHlawka330Band1Box0500_1.Valid model_relativeHlawka330Band1Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0500_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_2_valid : leaf_relativeHlawka330Band1Box0500_2.Valid model_relativeHlawka330Band1Box0500 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0500_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_3_valid : leaf_relativeHlawka330Band1Box0500_3.Valid model_relativeHlawka330Band1Box0500 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0500_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_4_valid : leaf_relativeHlawka330Band1Box0500_4.Valid model_relativeHlawka330Band1Box0500 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0500_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_5_valid : leaf_relativeHlawka330Band1Box0500_5.Valid model_relativeHlawka330Band1Box0500 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0500_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_6_valid : leaf_relativeHlawka330Band1Box0500_6.Valid model_relativeHlawka330Band1Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0500_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_7_valid : leaf_relativeHlawka330Band1Box0500_7.Valid model_relativeHlawka330Band1Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0500_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_8_valid : leaf_relativeHlawka330Band1Box0500_8.Valid model_relativeHlawka330Band1Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0500_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_9_valid : leaf_relativeHlawka330Band1Box0500_9.Valid model_relativeHlawka330Band1Box0500 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0500_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_10_valid : leaf_relativeHlawka330Band1Box0500_10.Valid model_relativeHlawka330Band1Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0500_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_11_valid : leaf_relativeHlawka330Band1Box0500_11.Valid model_relativeHlawka330Band1Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0500_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_12_valid : leaf_relativeHlawka330Band1Box0500_12.Valid model_relativeHlawka330Band1Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0500_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0500_13_valid : leaf_relativeHlawka330Band1Box0500_13.Valid model_relativeHlawka330Band1Box0500 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0500) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0500_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0500 : tree_relativeHlawka330Band1Box0500.Valid model_relativeHlawka330Band1Box0500 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0500_0_valid,leaf_relativeHlawka330Band1Box0500_1_valid⟩,leaf_relativeHlawka330Band1Box0500_2_valid⟩,leaf_relativeHlawka330Band1Box0500_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0500_4_valid,leaf_relativeHlawka330Band1Box0500_5_valid⟩,leaf_relativeHlawka330Band1Box0500_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0500_7_valid,leaf_relativeHlawka330Band1Box0500_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0500_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0500_10_valid,leaf_relativeHlawka330Band1Box0500_11_valid⟩,leaf_relativeHlawka330Band1Box0500_12_valid⟩,leaf_relativeHlawka330Band1Box0500_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0500 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0500.orders model_relativeHlawka330Band1Box0500.signs := by
    simpa only [model_relativeHlawka330Band1Box0500,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0500.orders model_relativeHlawka330Band1Box0500.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0500.orders model_relativeHlawka330Band1Box0500.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0500.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0500_0_valid
    · exact cap_relativeHlawka330Band1Box0500_1_valid
    · exact cap_relativeHlawka330Band1Box0500_2_valid
    · exact cap_relativeHlawka330Band1Box0500_3_valid
    · exact cap_relativeHlawka330Band1Box0500_4_valid
    · exact cap_relativeHlawka330Band1Box0500_5_valid
    · exact cap_relativeHlawka330Band1Box0500_6_valid
    · exact cap_relativeHlawka330Band1Box0500_7_valid
    · exact cap_relativeHlawka330Band1Box0500_8_valid
  have hExtra : model_relativeHlawka330Band1Box0500.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0500.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0500,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0500.signs i (model_relativeHlawka330Band1Box0500.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0500 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0500,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0500 valid_relativeHlawka330Band1Box0500
private def model_relativeHlawka330Band1Box0501 : ChartReplay 64 99 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative541d160n64 (by decide) (541/381:ℚ) 5232618899102728643713421890137777957039966073128248445538985392529881028755414408466298149510307590105944972495434890237546478790960511938228530185137844385899998324690090055616632343544893455490469505153443750891729272960239014098148975159051748907442344277328979854500818978051983708769630947160657367368294780459219401069616529197676704373008812710784997618440494662300936404194607358236707035977509722642656202645275965277201729634071270428085468456708677468273758182321357972465635137785291500421489602631292634516283334103583465740664974856307512710073872453760076243424786760417419186883142944655360026342815578857262339921975020681055030487386100843147455241102898303017577185890029378525327111372367286778720142701307732126823672668002306241163332952061761586223683695239846400430471176377804244856709709122070646925008896470275745576171222669358470846111089641284530696667056537940425876043594017187395991233325178487528174510168610513234575174923749571490451291404508083475019682739374594817603168551271666808683881857010698555970982442652760990533944257452857799991783823630067603587865977301230152878478134501897087907561958440209152675485079460760900831622187740526574591490783865200190862912420270669143423872682162474452018080124529285697212725460129363754659396107094480965539886926003507037432890447349465977809490130091485131689554955182337797455106334788955358079272161594348966302993319621676818036326327512395176011826345000048678414974184058684312378293612657309537957176064411806185909548305001924452101994995283777828116256897104571777176851870139704827105421557205336661264708068112593222612947858361383380701529053605522631798233093953172984745070334267910896303692015274667758128935299616207821011795322657482667321009498869658435996560018217059736362986012361692998423175654558579190641316037796053181255266931525798365257133681057941516530202866042575697246919625431979431494364903933049751824012819051976406096430381649060613896644559102461152374887833140307072922447165746020687818832120910718026351067857677017756153286529518981297723695794689551933503887490507486222768017337256718628967120465673220176614411568702236493169228471134048645542019593588931619537122790461169349934300112619504564341888623299253707458210785004963034977736999913642517705442334866850334069516588323927890755695438284224059149938348583051352029318528716453630391010006791309325193886679074858130323352459080627708112959581731362054792719986398693828385497357329104693247324610780516160604433550925130215127418153117152743834958343150015422001204420135 j.val
  caps := ![cap_relativeHlawka330Band1Box0500_1,cap_relativeHlawka330Band1Box0500_2,cap_relativeHlawka330Band1Box0500_7,cap_relativeHlawka330Band1Box0500_0,cap_relativeHlawka330Band1Box0500_8,cap_relativeHlawka330Band1Box0500_4,cap_relativeHlawka330Band1Box0500_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0501_0 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782951006379196746359108935561749776132444234195133960555883056350953364412936176886246434618225082619738640387885557836592286794108921232694959631030929628521776587863332478252474599027897432192356114716454940051452167406830890022845006346662144 (-109471607539390694272207/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_1 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782757686054506503567217394270589478654112624379117111617314822335071346393132989036765205123470757645686181537554579771379219236424415220640733437936198891151172680174571227914671212231705453367407111170123771830591035185575026590450247633453184 (-109466013615873296084707/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_2 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782942697408087016309269145498306375290371080765109797864380706581467057512752769478408810441153107149473288084096406714841800587919381797541432498639859200195697378402376157872294956157945921850576857032021968934579366300584040459260680390258944 (-87577091466683340985823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_3 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782757451632123843542139985320430497605099227073488024629765570973748343923665115501228576126085863909830728694650292366398498444328352014800812334209664412362817879247995012618823822673393777698002863681554484161698663622873190633044936396058882 (-437864024564906635603801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_4 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782793109881180646460068941258490603486629545645409796619740385373171794398812340613403813087475081647720635447366271817476718909175003596265861878420920148059853333590842366710284877510330963795531869935993213535117734945294614743194810319319299 (-87573630341017909195823/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_5 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782767792263881566133117853733932318392499664574775314900983361469166599866779167868507853863466372568168844840467108341324293161106225191902161807494578106432329275280890368649454903680171283819746900386888360497914065032785611375691575089115395 (-437865217045834590703801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_6 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3783491349970642855972317031784974924792000892310767808539685512349212844431212566482704826756691709656706479637672799145873877141739346726178849169052634364435221822864074304857974894088893731300101780692054043884522832309156157512189967456481539 (-437948969470857723256309/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_7 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3781895350297360619504693655321559097848786490194003369160568323391992497441160103580554849956143859613466416171108319387432146533276480050677490338629687734912585108139485089859072121843568956575385220398979362191901074599905196096342235693920512 (-437764240978730279623369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_8 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3781953096344226495804719838654063849627186935818458678751123325871820397176834405735793630158225720279573301648293198758633883616826535208436780410287362697178691335824150894391907685836622049496991065235437027978210642018416051177863740579590402 (-87554186102998249059611/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_9 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3779109891455750547127513060732133204639312488823664090975453512418813350074457683004851042364945750227757245438322564518951088854741250778627728392575931989889418941558544817691125421849048791025121378522470179648900287947646447741008911156011138 (-218720904684901431498227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_10 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3782849241018301976501818521406819294313290410080913006633221719499424119681799985304167151527828538515728717037879938798608427889764282133209348845858714380185682081013470202017188809881527242781875616905332553581864182683565976309240595740045574 (-54734331184294196231651/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_11 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3783346555079110264822468207403854318693830227411808238795825976863785749851059425522517970387389763525403938196650338278961742106009594220373662783495876267952349105354786847320212084043137531827231452052123168960773651665125735546234134873977091 (-437932212158073258323227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0501_12 : ReplayLeaf 99 7 := (decodeReplayLeaf 16 3776639522343025506557355527728320394500244761445140547525909797063102012883974234440090920736790856778984829487456314642582683555694868924498162137951368579773055239215818720420773984658234577328499448698036137544270961384376855784319517120426114 (-437155858623221559379981/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0501 : ChartTree 99 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0501_0)
            (.leaf leaf_relativeHlawka330Band1Box0501_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0501_2)
            (.leaf leaf_relativeHlawka330Band1Box0501_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0501_4)
            (.leaf leaf_relativeHlawka330Band1Box0501_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0501_6)
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0501_7)
              (.leaf leaf_relativeHlawka330Band1Box0501_8)))))
      (.leaf leaf_relativeHlawka330Band1Box0501_9))
    (.split 2 true
      (.leaf leaf_relativeHlawka330Band1Box0501_10)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0501_11)
        (.leaf leaf_relativeHlawka330Band1Box0501_12)))

private def supportIndex_relativeHlawka330Band1Box0501 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0501_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0501.support (supportIndex_relativeHlawka330Band1Box0501 0 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0501_through99 : ∀ j : Fin 35, ((model_relativeHlawka330Band1Box0501.support (supportIndex_relativeHlawka330Band1Box0501 64 (by decide) j)).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0501 : ∀ j, ((model_relativeHlawka330Band1Box0501.support j).witness).Valid supportGridRelative541d160n64 (541/381:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0501 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0501_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0501 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0501_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0501_0_valid : leaf_relativeHlawka330Band1Box0501_0.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0501_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_1_valid : leaf_relativeHlawka330Band1Box0501_1.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0501_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_2_valid : leaf_relativeHlawka330Band1Box0501_2.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0501_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_3_valid : leaf_relativeHlawka330Band1Box0501_3.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0501_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_4_valid : leaf_relativeHlawka330Band1Box0501_4.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0501_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_5_valid : leaf_relativeHlawka330Band1Box0501_5.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0501_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_6_valid : leaf_relativeHlawka330Band1Box0501_6.Valid model_relativeHlawka330Band1Box0501 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0501_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_7_valid : leaf_relativeHlawka330Band1Box0501_7.Valid model_relativeHlawka330Band1Box0501 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0501_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_8_valid : leaf_relativeHlawka330Band1Box0501_8.Valid model_relativeHlawka330Band1Box0501 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0501_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_9_valid : leaf_relativeHlawka330Band1Box0501_9.Valid model_relativeHlawka330Band1Box0501 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0501_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_10_valid : leaf_relativeHlawka330Band1Box0501_10.Valid model_relativeHlawka330Band1Box0501 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0501_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_11_valid : leaf_relativeHlawka330Band1Box0501_11.Valid model_relativeHlawka330Band1Box0501 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0501_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0501_12_valid : leaf_relativeHlawka330Band1Box0501_12.Valid model_relativeHlawka330Band1Box0501 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0501_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0501 : tree_relativeHlawka330Band1Box0501.Valid model_relativeHlawka330Band1Box0501 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0501_0_valid,leaf_relativeHlawka330Band1Box0501_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0501_2_valid,leaf_relativeHlawka330Band1Box0501_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0501_4_valid,leaf_relativeHlawka330Band1Box0501_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0501_6_valid,⟨leaf_relativeHlawka330Band1Box0501_7_valid,leaf_relativeHlawka330Band1Box0501_8_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0501_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0501_10_valid,⟨leaf_relativeHlawka330Band1Box0501_11_valid,leaf_relativeHlawka330Band1Box0501_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0501 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(541/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0501.orders model_relativeHlawka330Band1Box0501.signs := by
    simpa only [model_relativeHlawka330Band1Box0501,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0501.orders model_relativeHlawka330Band1Box0501.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0501.orders model_relativeHlawka330Band1Box0501.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0501.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0500_1_valid
    · exact cap_relativeHlawka330Band1Box0500_2_valid
    · exact cap_relativeHlawka330Band1Box0500_7_valid
    · exact cap_relativeHlawka330Band1Box0500_0_valid
    · exact cap_relativeHlawka330Band1Box0500_8_valid
    · exact cap_relativeHlawka330Band1Box0500_4_valid
    · exact cap_relativeHlawka330Band1Box0500_5_valid
  have hExtra : model_relativeHlawka330Band1Box0501.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0501.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0501,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0501.signs i (model_relativeHlawka330Band1Box0501.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0501 p (27/8 : ℝ) (541/160:ℚ) (541/381:ℚ) supportGridRelative541d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative541d160n64,support_relativeHlawka330Band1Box0501,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0501 valid_relativeHlawka330Band1Box0501
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(541/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0500 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0501 p ha hb X h he ht

#print axioms solution
