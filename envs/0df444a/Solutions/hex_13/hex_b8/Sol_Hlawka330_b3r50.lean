-- Prove2me | solution 1 for Hlawka330.b3r50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:32:01.489513+00:00
-- url     : https://prove2.me/submissions/722b289e-3ac3-4834-acc9-0b20d9b84f12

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

def gridExponentsRelative279d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219749956070, 10219749956073), (10440863269732, 10440863269735), (10663327549690, 10663327549693),
  (10887130701116, 10887130701119), (11112260914282, 11112260914285), (11338706653794, 11338706653797), (11566456648382, 11566456648385),
  (11795499881202, 11795499881205), (12025825580632, 12025825580635), (12257423211518, 12257423211521), (12490282466848, 12490282466851),
  (12724393259829, 12724393259832), (12959745716335, 12959745716338), (13196330167715, 13196330167718), (13434137143927, 13434137143930),
  (13673157366994, 13673157366997), (13913381744745, 13913381744748), (14154801364845, 14154801364848), (14397407489078, 14397407489081),
  (14641191547887, 14641191547890), (14886145135141, 14886145135144), (15132260003131, 15132260003134), (15379528057771, 15379528057774),
  (15627941353998, 15627941354001), (15877492091364, 15877492091367), (16128172609805, 16128172609808), (16379975385578, 16379975385581),
  (16632893027358, 16632893027361), (16886918272494, 16886918272497), (17142043983407, 17142043983410), (17398263144119, 17398263144122),
  (17655568856927, 17655568856930), (17913954339194, 17913954339197), (18173412920256, 18173412920259), (18433938038454, 18433938038457),
  (18695523238261, 18695523238264), (18958162167523, 18958162167526), (19221848574795, 19221848574798), (19486576306766, 19486576306769),
  (19752339305784, 19752339305787), (20019131607459, 20019131607462), (20286947338350, 20286947338353), (20555780713734, 20555780713737),
  (20825626035446, 20825626035449), (21096477689794, 21096477689797), (21368330145539, 21368330145542), (21641177951948, 21641177951951),
  (21915015736903, 21915015736906), (22189838205075, 22189838205078), (22465640136156, 22465640136159), (22742416383147, 22742416383150),
  (23020161870694, 23020161870697), (23298871593487, 23298871593490), (23578540614697, 23578540614700), (23859164064471, 23859164064474),
  (24140737138459, 24140737138462), (24423255096403, 24423255096406), (24706713260749, 24706713260752), (24991107015318, 24991107015321),
  (25276431804003, 25276431804006), (25562683129506, 25562683129509), (25849856552121, 25849856552124), (26137947688537, 26137947688540),
  (26426952210688, 26426952210691)
]

def supportGridRelative279d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative279d80n64[i.val]!⟩

theorem supportGridValidRelative279d80n64 : supportGridRelative279d80n64.Valid (279/199:ℚ) (279/199:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0500_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_0_valid : cap_relativeHlawka330Band3Box0500_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_1_valid : cap_relativeHlawka330Band3Box0500_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_2_valid : cap_relativeHlawka330Band3Box0500_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_2) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(6693/4000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_3_valid : cap_relativeHlawka330Band3Box0500_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_3) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_4_valid : cap_relativeHlawka330Band3Box0500_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_5_valid : cap_relativeHlawka330Band3Box0500_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_5) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_6_valid : cap_relativeHlawka330Band3Box0500_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_6) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_7_valid : cap_relativeHlawka330Band3Box0500_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_7) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0500_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961975026767/10000000000000:ℚ),(1688367/100000000:ℚ),(1688367/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0500_8_valid : cap_relativeHlawka330Band3Box0500_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0500_8) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0500 : ChartReplay 64 101 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 32704641388708853712632167713589018423984452409031891450180371971387990906469854138943096404318661968148692529754305881428995580559241932286244297490026941279064959384328635743710146472127311670365082619418743247376241944837224137489386190316724638608841249262545222833422107902235648238963960700152981558328877428736825597354016844167233025169693504037240013705650038347830501008940290591100626138781882236315783820012471306080230788631299144496422228118792441734023350448558849588195398701564176586420604910939454796553980609118815921817743070482182609314842061026949871394948712877005961719593162549264291965129417848843045586422805987466849123672922502777727284819209607383578462876959184768673662288763520930733676099217170408128028203227158337693005339631039269622037334003010408378997279446025752744950336845165591342182872752793069331395130193072605891143653605501942679796190729045866214371048436123506653065722359725958803448010476177088010104597704073403455123015654842442701384578078707715939600681454816056124508494712500558845249095110091198850622940789543685219817345887425308415536042950669714920884398457853317711374385393708270457451990695642672325076090311742242841681652781954579746537617325313259490642748847718226464196720178884964706365355217698351418039942912344575073587997264766751407348506791653727433446977418613525713786918515275763733296846213048296888176883921971378842075584187253802073327140389339016457037203690091533731204957903516056263290417657769970660926434301236862834948151019383579019750194083905694824013606434702552669674120891507551753544669927265774797251273804202702725026148648633069852992374202373419830838956716337001134083405789616479499642911550195919918902262067786596468207176309284148487013458689516164983758805032144364441162138987647156016407272165401562479361156857377241880307548733225618707042014102263134467901898577963689891970637058098538468912357535685209490180598901588072159784604642769320957656013150637501798124183674416592940898365139620838264243069961565337171611319551368000910361528543337174078829030093451632535316294396193616578893879086547732746682204805336979991151027370342295777629170619312927748110270732347130589266487808558632945920079405780893600340273963983570481970287380184930473147826618304246455707389333476199298858168712328182254821183125963577010306424699632555794880337242833579985309880495612733412379312054824654119531651970538141151194412509647028987827786647842967118776139983166990852477705620391592002984261897896339487889792845051086042048299730944006510878635326883803091942376923587981250015220838780694670525971073 j.val
  caps := ![cap_relativeHlawka330Band3Box0500_0,cap_relativeHlawka330Band3Box0500_1,cap_relativeHlawka330Band3Box0500_2,cap_relativeHlawka330Band3Box0500_3,cap_relativeHlawka330Band3Box0500_4,cap_relativeHlawka330Band3Box0500_5,cap_relativeHlawka330Band3Box0500_6,cap_relativeHlawka330Band3Box0500_7,cap_relativeHlawka330Band3Box0500_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0500_0 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976044436250718116543642534777229952412311115544873327705844893755921285821652491139424718124361114926228385248064845907242052150787274343905591961259330182162590326524987764696974494090788197154273568601162308128153040659328236458036091798052993 (-915036838249529011192323/199812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_1 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3975973979301340112535337570975648798490195751373811805522337349397518335771682508223565329333223353957723473666972724079829704898765151236472830265911710861124938479956558822415428233177169034435633449970894137330750547419442561606881913838661761 (-366008259506766122047503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_2 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3975972520673183026608866559256676278650678690329917923683304414112676077322229713490434880748189196781566555278837052422219911839543196178976088929619986119616368969527024564157710226273819511828438119478842258138594954844259746072412586281971841 (-36600811737221931393/7992500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_3 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976018623741722442238640996277193163831674190323789169555197734272992823551946452061377215316213506814963308064495336766671794930548936606555799129781030622458064666553262556319811113471792426807446471773447722981788006987215923966743963616702593 (-1830061795591018400227809/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_4 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3975916103019816911240840382212420645849829051810242014028472809345872680024742343320808455829283290131253084870751549047046249037760219689260605598693823451401409926091077386745602633936539777779783217968914758846403179540231730517163176217624705 (-457503653683892443485081/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_5 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3965801532580011044978389111316992027682111564149178383280466483531659747438928556288929906854028691475671819203397573886850262785551688392335304136698372902592869125803351720267850564369882964913689487440953372744384419484347028693917267809104001 (-456339786461922793027419/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_6 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976748172242701471012334485925625516885920445970043168975200824988733331891421121138998929334128915233144519660685902496825022048917397471913183469903810987877335223291763881647969308917748756540124261289671654813500525836493635498370387129508098 (-1830397658367002223306837/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_7 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976459702477684615165634409050567709345048382943916850035105304962898056821991334251296839084370852195580366275540116946777266336550139275138494470981736830089799904062796696535742267289228998017886519794153048880728011460140691139753684058480771 (-7149471983541997796571/1561035156250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_8 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976698813307738998589507111669058547333701399108524214750995116599302804377705586519187142436067780682452260953906544304311746032336713241685417828391171806176166568626861682798448594965148506844613485920554401341617435539094286389612311635140872 (-366074982906642474982497/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_9 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976643229156177403113590818981077315808794237632939454250618026375003436088789178853669154307308004905246926651155481455335191140556207468333644878399873456869379940263452635618374492700145051667636312950399128873013986964582599602881315026346248 (-228793662631320837555897/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_10 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976205015582666898835124565393729643879440386564596301293857205517197009151445712372814893434757221414625296657432008102386584607128033850566497144337042210091527833817805110774945982722201429693284357026828248068558640809733161766014325689524482 (-457536895950441672001713/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_11 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3975888336990967156116859791347353172242959660697804580979936784736412696208983776261824889679270345168787771924634842178022829221966630297615761664306634419558682226298005204506645601617526460684111576108689644802324763454955907925024461894897795 (-114375114296143356273261/24976562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_12 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976178942604356640405221303250340771368444094992334336895635947711634527236571517826616907617204568305778133652249733795877822548739358727908111798690908446819392779200214716847244116080500878895799141052167088005052986370558617698097935028953352 (-1830135612255153427184691/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_13 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976049254933023460949106349255072786151843697846724668479580990684506788787939343660985648736153255103259877600351406290542394239697525573979833578790451074022593471527133375348244872678506239323780473459754154729872374933629732493956213638799624 (-7148734006445658040017/1561035156250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0500_14 : ReplayLeaf 101 9 := (decodeReplayLeaf 16 3976552768163500108213755190072874272021461687336438300817011758616893628395626807619857444069442910528630903875067346581876145488109886375546611704544677282456470423294504296503375970499684915844126735291245762305057648914628283426788297462620421 (-73212305862454204827/15985000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0500 : ChartTree 101 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0500_0)
            (.leaf leaf_relativeHlawka330Band3Box0500_1))
          (.leaf leaf_relativeHlawka330Band3Box0500_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0500_3)
          (.leaf leaf_relativeHlawka330Band3Box0500_4)))
      (.leaf leaf_relativeHlawka330Band3Box0500_5))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0500_6)
            (.leaf leaf_relativeHlawka330Band3Box0500_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0500_8)
            (.leaf leaf_relativeHlawka330Band3Box0500_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0500_10)
            (.leaf leaf_relativeHlawka330Band3Box0500_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0500_12)
            (.leaf leaf_relativeHlawka330Band3Box0500_13))))
      (.leaf leaf_relativeHlawka330Band3Box0500_14))

private def supportIndex_relativeHlawka330Band3Box0500 {n : ℕ} (start : ℕ) (h : start+n≤101)
    (j : Fin n) : Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0500_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0500.support (supportIndex_relativeHlawka330Band3Box0500 0 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0500_through101 : ∀ j : Fin 37, ((model_relativeHlawka330Band3Box0500.support (supportIndex_relativeHlawka330Band3Box0500 64 (by decide) j)).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0500 : ∀ j, ((model_relativeHlawka330Band3Box0500.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0500 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0500_through64 a
    rwa [hEq] at hValid
  by_cases ht101 : j.val<101
  · let a : Fin 37 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0500 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0500_through101 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0500_0_valid : leaf_relativeHlawka330Band3Box0500_0.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_1_valid : leaf_relativeHlawka330Band3Box0500_1.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_2_valid : leaf_relativeHlawka330Band3Box0500_2.Valid model_relativeHlawka330Band3Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0500_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_3_valid : leaf_relativeHlawka330Band3Box0500_3.Valid model_relativeHlawka330Band3Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_4_valid : leaf_relativeHlawka330Band3Box0500_4.Valid model_relativeHlawka330Band3Box0500 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_5_valid : leaf_relativeHlawka330Band3Box0500_5.Valid model_relativeHlawka330Band3Box0500 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0500_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_6_valid : leaf_relativeHlawka330Band3Box0500_6.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_7_valid : leaf_relativeHlawka330Band3Box0500_7.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_8_valid : leaf_relativeHlawka330Band3Box0500_8.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_9_valid : leaf_relativeHlawka330Band3Box0500_9.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_10_valid : leaf_relativeHlawka330Band3Box0500_10.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_11_valid : leaf_relativeHlawka330Band3Box0500_11.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_12_valid : leaf_relativeHlawka330Band3Box0500_12.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0500_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_13_valid : leaf_relativeHlawka330Band3Box0500_13.Valid model_relativeHlawka330Band3Box0500 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0500_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0500_14_valid : leaf_relativeHlawka330Band3Box0500_14.Valid model_relativeHlawka330Band3Box0500 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0500) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0500_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0500 : tree_relativeHlawka330Band3Box0500.Valid model_relativeHlawka330Band3Box0500 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0500_0_valid,leaf_relativeHlawka330Band3Box0500_1_valid⟩,leaf_relativeHlawka330Band3Box0500_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0500_3_valid,leaf_relativeHlawka330Band3Box0500_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0500_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0500_6_valid,leaf_relativeHlawka330Band3Box0500_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0500_8_valid,leaf_relativeHlawka330Band3Box0500_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0500_10_valid,leaf_relativeHlawka330Band3Box0500_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0500_12_valid,leaf_relativeHlawka330Band3Box0500_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0500_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0500 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0500.orders model_relativeHlawka330Band3Box0500.signs := by
    simpa only [model_relativeHlawka330Band3Box0500,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0500.orders model_relativeHlawka330Band3Box0500.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0500.orders model_relativeHlawka330Band3Box0500.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0500.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0500_0_valid
    · exact cap_relativeHlawka330Band3Box0500_1_valid
    · exact cap_relativeHlawka330Band3Box0500_2_valid
    · exact cap_relativeHlawka330Band3Box0500_3_valid
    · exact cap_relativeHlawka330Band3Box0500_4_valid
    · exact cap_relativeHlawka330Band3Box0500_5_valid
    · exact cap_relativeHlawka330Band3Box0500_6_valid
    · exact cap_relativeHlawka330Band3Box0500_7_valid
    · exact cap_relativeHlawka330Band3Box0500_8_valid
  have hExtra : model_relativeHlawka330Band3Box0500.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0500.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0500,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0500.signs i (model_relativeHlawka330Band3Box0500.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0500 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0500,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0500 valid_relativeHlawka330Band3Box0500
private def model_relativeHlawka330Band3Box0501 : ChartReplay 64 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 9168206908406414653996963773711903868868141026602963591357976206339204326573507141530403634738594678785480343131785089121640336698026568917145708018013460372447811831193242675566574090673242087866005158712016261144776596938017705002217518963123434236946330697492131668423199609178539179411350741723925670808211474000921854171635435684175091924595941454633926446309794847231325719528596053138912229990157913471916153677716343685700873093032183043912950258365594542576287262279317965503025373338743183650385334147030811832581874164821198262744255403526743901833284104990261039137969797545322642175160297437269457139266754705823387540736721384990605469272382796074892304105538690300550922654699938932054462026704454173670260175195483492559307118613338592199865082324665441322047052349244531345667648215709 j.val
  caps := ![cap_relativeHlawka330Band3Box0500_6,cap_relativeHlawka330Band3Box0500_0,cap_relativeHlawka330Band3Box0500_4,cap_relativeHlawka330Band3Box0500_5,cap_relativeHlawka330Band3Box0500_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0501_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3976735487387119902308401814718431902839840569399535324654730313701266418805942710291448305074534092387838068565268002735236202225024230327165654934958891997932148246115307504407965386887893691055446977524346659154391475258409752352797141908431104 (-18303917585280081591/3996250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0501_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3977077483596118498139865006771954822411099960706709354574429753628477763065664974092125790195940420044529655451697112844070082626867023614059529236293791177688330643037229184114838236545773671290210224939728762242125638837083824009572209481326849 (-146443935879572896233/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0501_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3973199277842389405364160909280217108172132968387906306771090864915927907971663183939145716154248692558716428618834804381735917888563734893987856070586122696421988498575442586409346067619678698447909698554022344198592374488226464102746962938024064 (-228595516205126687799647/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0501_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3977166069209736288025876319099500113341716367290654868317204384895604898782008284765756188241989356600498296909524185747737272214938950786194963964719450396545189917474075019249322720331485093168090893642880985029446845963657018962065297528955136 (-146447195530787642193/31970000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0501 : ChartTree 31 5 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0501_0)
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0501_1)
        (.leaf leaf_relativeHlawka330Band3Box0501_2))
      (.leaf leaf_relativeHlawka330Band3Box0501_3))

private theorem support_relativeHlawka330Band3Box0501 : ∀ j, ((model_relativeHlawka330Band3Box0501.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0501_0_valid : leaf_relativeHlawka330Band3Box0501_0.Valid model_relativeHlawka330Band3Box0501 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0501) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0501_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0501_1_valid : leaf_relativeHlawka330Band3Box0501_1.Valid model_relativeHlawka330Band3Box0501 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0501_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0501_2_valid : leaf_relativeHlawka330Band3Box0501_2.Valid model_relativeHlawka330Band3Box0501 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0501) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0501_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0501_3_valid : leaf_relativeHlawka330Band3Box0501_3.Valid model_relativeHlawka330Band3Box0501 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0501) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0501_3 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0501 : tree_relativeHlawka330Band3Box0501.Valid model_relativeHlawka330Band3Box0501 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0501_0_valid,⟨⟨leaf_relativeHlawka330Band3Box0501_1_valid,leaf_relativeHlawka330Band3Box0501_2_valid⟩,leaf_relativeHlawka330Band3Box0501_3_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0501 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0501.orders model_relativeHlawka330Band3Box0501.signs := by
    simpa only [model_relativeHlawka330Band3Box0501,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0501.orders model_relativeHlawka330Band3Box0501.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0501.orders model_relativeHlawka330Band3Box0501.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0501.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0500_6_valid
    · exact cap_relativeHlawka330Band3Box0500_0_valid
    · exact cap_relativeHlawka330Band3Box0500_4_valid
    · exact cap_relativeHlawka330Band3Box0500_5_valid
    · exact cap_relativeHlawka330Band3Box0500_7_valid
  have hExtra : model_relativeHlawka330Band3Box0501.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0501.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0501,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0501.signs i (model_relativeHlawka330Band3Box0501.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0501 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0501,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0501 valid_relativeHlawka330Band3Box0501
private def model_relativeHlawka330Band3Box0502 : ChartReplay 64 42 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative279d80n64 (by decide) (279/199:ℚ) 12508271191881881904587099600962257066668707478090973240123396505542137008673203828461150843981286081626781393830021894685921907723358123444587644425845888774709139739389561864544864929346169537076940811242255800478485661327865334761939174825629083706506472027238414004583049092870775899306330227272295997550451395971520325358056811551825245283986861588466729884367748234305163251229621178294103025357462293389325019906068245725214807858878009161426143476371498405696012088552669363004046894235135484881188773196132572453139961639676635858758680421718542139374781731758026198668176247107274023726849165160890236883751944612171852034307238118635126345707615383149510014841113372127558826402511589217436797863298594163460848230773492225708011263477672967115994296122405988385933540723585073416394266433073765566776712318721956007922134603839530034584029795241319051411041772459012635033273486074322879523903905240784130602235950399361698909712995504143103516758085705637761027559462311372367260879044871986436719332883932137352999091559647366867390338056388774203106180510399826501706520459 j.val
  caps := ![cap_relativeHlawka330Band3Box0500_0,cap_relativeHlawka330Band3Box0500_6,cap_relativeHlawka330Band3Box0500_2,cap_relativeHlawka330Band3Box0500_8,cap_relativeHlawka330Band3Box0500_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0502_0 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3976711393975595076521360639094782944555860341668901759661940457131044660077980615854569182044733602631919385060684606342028550309941156501040160240197808321178369223900112569408661248373788713919381137697058041117790984975502335326931828475973761 (-146430453551130853701/31970000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_1 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3976040581304874070385742431906606143819625312861648851322038524711901778470176819901046780728803511136282330763594936426470421090406172906691427404477344497280466866451776557736685509603591892722061478727965233108044844613000313428055778546786562 (-9150359558278838463/1998125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_2 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3975472393543785039090673492765381589456743561377324581946051566791314740470317592948083035072865051262390308485411676236654962140154044858177402383116880725334538721747379378434674675653619248727269045803943248020096188293398342031437284624797826 (-29276966252755741023/6394000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_3 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3971123389505390559689167906425867699810767202280222876996298669906565576346076020939626121209283782740431782358332468647042913783523191225255493886662420197804532679108285293336830877258960008673973107898195019780508501345600971348959546436067588 (-456952167560990052395463/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_4 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3975929282767094455556365955117674251177146314857801583093199395344124382689856584902124072130266006364829302097343669508446564036096817691659382208375229751719439234036726256200987056209428543539921892589465186643256683176788676936267847452696834 (-228752585858706683237853/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_5 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3975381333471686180634486998289456235090444195520195592543779154878306716109807834595223676646297071173672468665062525873126548053584463643441671393901860350363483054623233119995528955347797092434793666399476636303779992271886018448542020894658690 (-3659537023481212323099237/799250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0502_6 : ReplayLeaf 42 5 := (decodeReplayLeaf 16 3972658934250943690727766925509445325100849113289066974201278370156080361315960401322065699859617234894290015088798959247524799907037063618690540309979542815877822208575837187241427499236910431789359083337684373410869184752969940639773411744784644 (-228564430096590034193397/49953125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0502 : ChartTree 42 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0502_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0502_1)
          (.leaf leaf_relativeHlawka330Band3Box0502_2))
        (.leaf leaf_relativeHlawka330Band3Box0502_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0502_4)
          (.leaf leaf_relativeHlawka330Band3Box0502_5))
        (.leaf leaf_relativeHlawka330Band3Box0502_6)))

private theorem support_relativeHlawka330Band3Box0502 : ∀ j, ((model_relativeHlawka330Band3Box0502.support j).witness).Valid supportGridRelative279d80n64 (279/199:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0502_0_valid : leaf_relativeHlawka330Band3Box0502_0.Valid model_relativeHlawka330Band3Box0502 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0502_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_1_valid : leaf_relativeHlawka330Band3Box0502_1.Valid model_relativeHlawka330Band3Box0502 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0502_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_2_valid : leaf_relativeHlawka330Band3Box0502_2.Valid model_relativeHlawka330Band3Box0502 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0502_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_3_valid : leaf_relativeHlawka330Band3Box0502_3.Valid model_relativeHlawka330Band3Box0502 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0502_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_4_valid : leaf_relativeHlawka330Band3Box0502_4.Valid model_relativeHlawka330Band3Box0502 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0502_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_5_valid : leaf_relativeHlawka330Band3Box0502_5.Valid model_relativeHlawka330Band3Box0502 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0502_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0502_6_valid : leaf_relativeHlawka330Band3Box0502_6.Valid model_relativeHlawka330Band3Box0502 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0502) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0502_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0502 : tree_relativeHlawka330Band3Box0502.Valid model_relativeHlawka330Band3Box0502 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0502_0_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0502_1_valid,leaf_relativeHlawka330Band3Box0502_2_valid⟩,leaf_relativeHlawka330Band3Box0502_3_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0502_4_valid,leaf_relativeHlawka330Band3Box0502_5_valid⟩,leaf_relativeHlawka330Band3Box0502_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0502 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(279/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0502.orders model_relativeHlawka330Band3Box0502.signs := by
    simpa only [model_relativeHlawka330Band3Box0502,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0502.orders model_relativeHlawka330Band3Box0502.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0502.orders model_relativeHlawka330Band3Box0502.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0502.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0500_0_valid
    · exact cap_relativeHlawka330Band3Box0500_6_valid
    · exact cap_relativeHlawka330Band3Box0500_2_valid
    · exact cap_relativeHlawka330Band3Box0500_8_valid
    · exact cap_relativeHlawka330Band3Box0500_5_valid
  have hExtra : model_relativeHlawka330Band3Box0502.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0502.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0502,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0502.signs i (model_relativeHlawka330Band3Box0502.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0502 p (139/40 : ℝ) (279/80:ℚ) (279/199:ℚ) supportGridRelative279d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative279d80n64,support_relativeHlawka330Band3Box0502,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0502 valid_relativeHlawka330Band3Box0502
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(279/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0500 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0501 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0502 p ha hb X h he ht

#print axioms solution
