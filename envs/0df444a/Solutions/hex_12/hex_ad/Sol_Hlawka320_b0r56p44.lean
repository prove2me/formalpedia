-- Prove2me | solution 1 for Hlawka320.b0r56p44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:04:00.739768+00:00
-- url     : https://prove2.me/submissions/3be38f20-66ab-4e4a-9e4a-d2cc6df93ceb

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

def gridExponentsRelative103d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227468408231, 10227468408234), (10456519591635, 10456519591638), (10687140331204, 10687140331207),
  (10919317714672, 10919317714675), (11153039124975, 11153039124978), (11388292229306, 11388292229309), (11625064968731, 11625064968734),
  (11863345548319, 11863345548322), (12103122427765, 12103122427768), (12344384312470, 12344384312473), (12587120145048, 12587120145051),
  (12831319097239, 12831319097242), (13076970562200, 13076970562203), (13324064147149, 13324064147152), (13572589666350, 13572589666353),
  (13822537134412, 13822537134415), (14073896759885, 14073896759888), (14326658939139, 14326658939142), (14580814250507, 14580814250510),
  (14836353448683, 14836353448686), (15093267459351, 15093267459354), (15351547374046, 15351547374049), (15611184445221, 15611184445224),
  (15872170081521, 15872170081524), (16134495843248, 16134495843251), (16398153438002, 16398153438005), (16663134716499, 16663134716502),
  (16929431668552, 16929431668555), (17197036419207, 17197036419210), (17465941225025, 17465941225028), (17736138470510, 17736138470513),
  (18007620664663, 18007620664666), (18280380437671, 18280380437674), (18554410537712, 18554410537715), (18829703827881, 18829703827884),
  (19106253283221, 19106253283224), (19384051987866, 19384051987869), (19663093132278, 19663093132281), (19943370010583, 19943370010586),
  (20224876018003, 20224876018006), (20507604648371, 20507604648374), (20791549491728, 20791549491731), (21076704232009, 21076704232012),
  (21363062644798, 21363062644801), (21650618595163, 21650618595166), (21939366035555, 21939366035558), (22229299003781, 22229299003784),
  (22520411621037, 22520411621040), (22812698090012, 22812698090015), (23106152693037, 23106152693040), (23400769790307, 23400769790310),
  (23696543818151, 23696543818154), (23993469287352, 23993469287355), (24291540781524, 24291540781527), (24590752955533, 24590752955536),
  (24891100533974, 24891100533977), (25192578309677, 25192578309680), (25495181142276, 25495181142279), (25798903956805, 25798903956808),
  (26103741742340, 26103741742343), (26409689550683, 26409689550686), (26716742495079, 26716742495082), (27024895748967, 27024895748970),
  (27334144544777, 27334144544780)
]

def supportGridRelative103d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative103d32n64[i.val]!⟩

theorem supportGridValidRelative103d32n64 : supportGridRelative103d32n64.Valid (103/71:ℚ) (103/71:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (257/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (301014465373/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1669212445429/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1551014465373/1250000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1551014465373/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(257/80:ℚ)) ⟨1551014465373, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14077328168413/10000000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14077328168413/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(257/80:ℚ)) ⟨14077328168413, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (257/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15001057/12850000:ℚ),(36942423/16062500:ℚ),(709413/1000000:ℚ),(301014465373/1250000000000:ℚ),(1669212445429/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560440_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_0_valid : cap_relativeHlawka320Band0BoxCap560440_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(156127/50000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_1_valid : cap_relativeHlawka320Band0BoxCap560440_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(1287071/50000000:ℚ),(156127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_2_valid : cap_relativeHlawka320Band0BoxCap560440_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_2) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_3_valid : cap_relativeHlawka320Band0BoxCap560440_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_3) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(1443333/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_4_valid : cap_relativeHlawka320Band0BoxCap560440_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_4) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1442093/100000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_5_valid : cap_relativeHlawka320Band0BoxCap560440_5.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_5) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1287071/50000000:ℚ),(1442093/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_6_valid : cap_relativeHlawka320Band0BoxCap560440_6.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_6) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560440_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4971755694333/5000000000000:ℚ),(2571933/100000000:ℚ),(2571933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560440_7_valid : cap_relativeHlawka320Band0BoxCap560440_7.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560440_7) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560440 : ChartReplay 64 95 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n64 (by decide) (103/71:ℚ) 147598106801775552555441025782759515338922011421745013715026360557454738826795750375825044355014228071764194332447563290095767121656632484953155888596582874246393737956969581709922206258730008107260537405140297780339471641321072109679021389035103389327139679752345478564718739796462602014971365283184874272812778264702360499587960657496358551824107760973696233442946027046030588446210721766946400725424167575482558541491860774205530280206073801601318983367072924225192136943380994522992354336457821387460000696596947248557578827917706124163759428718333777073516729587276137743161311147988230001283565718411948549400672340481445923116908288099386260891166738611344435348026555189854926317992816377265292144116375475854423357018068292045679960810453577059637701165462451092456832145842299015797801949831192209329455933847226778052500886462946096854245636516418085906767149760816691337679628764392824386690957458719650823423605480233035709000731200451715670860480560979285657559161411027252019119846735764793788478305788854808272620385614991138743020838431502312831356351012471803604089840039417904751429756475580488501581825163744106316217532058726133122938375663048468729792568567365864469940217862494543209871725598587010793245675388199448096381991074186711472046890190371073276779290579831725267779791321270783208129742656326839201340262999680327453176913669708579233541167818673881486271144972120098469072224105834246529893469910374636064251755891356508473535324609903461549188569282857865271517119615725615963846919670012338788761622498167638825146889172888429537263641081625732880048513852051709061734921250121578407436146960212590024818772101790368217781534383941167143587994562121344498787951003266559097855482854389844218867585178003612111395759588121319296746201909398227117175776604160395997351368399322281167493837796951115350039223045529261297957299799547940948464595937122819404208897049114731160628043509861756478466227121801772086458155100918003207556356516728577672123895087385996212341786435079126008694725916170657717554127302189915211893370695198344367969675705294667579402506647798420892081773744431643958716032102316711858084564856851396278862202800315918872127793745216411654045379599684722437278408165328283139917147862191058226035300150639217953515544702244583657882846042457998179593837521778192558417377630608278773828174366227514913061407069069131328255516570318719551758596307996587687516031206578414716636442276896778284055459839164 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560440_0,cap_relativeHlawka320Band0BoxCap560440_1,cap_relativeHlawka320Band0BoxCap560440_2,cap_relativeHlawka320Band0BoxCap560440_3,cap_relativeHlawka320Band0BoxCap560440_4,cap_relativeHlawka320Band0BoxCap560440_5,cap_relativeHlawka320Band0BoxCap560440_6,cap_relativeHlawka320Band0BoxCap560440_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560440_0 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3475367039381050198001812818482410658809412898974659621068710331619483713477580920465369437921541258803396430136707330656283398911510571350942770363130157717285476508661854233993389339645127511102417723090287287510772355480695504181920545899147520 (-20574462530746148268579/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_1 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3474371864273874325982358367044767207092501421177588423365453440263037110449130607197026670432808097860652226663819164908491879465973972200542810985699041782503155017691873486083356430759534714325549073022463001090465202073480597890318632779116800 (-128553569636525406834651/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_2 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3475533739741871715567450195592528843195909884758311478546339201701317678296263580806046583722506600259151429078674695145585035522863926229790105595493057853437999604482251754412273718493346303331410825799361404138444355763478563153453699558211712 (-128596558961939801159651/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_3 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3474379053226934946927695777448523250869192539959588234379732977660303177852938889624702521157269081486398794882643737594725767143258402771497822930306168620961972463102669248779286909537144714739802891132323207296708725424137000776865036605452548 (-514215334019584539693429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_4 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3464334496938674175778308458380812336189579731816230958364886100479059419321913833362246187384275359001617552313422010671740840641561342638350252160368476651100856355787539222008475179476717657641776389622891214145419691492051640150744693782184066 (-512728722503308488284607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_5 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3476628856924747278443143416089663241879544933038024366473899107285404477313379026725083164801811964020293189743350420587881420227425901605403321916415891479579831002922947957013324693405661804134502424362918767114141862564991622292278712174506244 (-20581932723680404013807/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_6 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3463326402553534531023334849437099328799661758029801442658057525400939263791508093539543587594729878933912848424116040019940321522876928516540521020962548711811715775429171150381403820043944148505255296190648564380009709483331584209310787031232642 (-512579524220114442984607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_7 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3476167409488446656023116176523319621996493575961963852745238954067304145307148368353824656289877237888064533931910440791216921062598182098301004671692649339706421892631729643725110020468203103524910469541113622196638035759673221697803379563688192 (-20579200531930891271807/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_8 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3474777779652475938788690175109284475831760201451545347785092705869728109774984258930251704410135159414390942532018394300532371791898657518152623641684113323217813843408675113227684225112418034755716926278533503353793173093573362875416024058200192 (-257137177817229126110523/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_9 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3475393086312428132684720877788293137129111331234556746442791762986314914421561826166390177848824783400898983729580933806828433563713725103130041819219003887985667405430786686593827535179903798832248868535259932863382856563821184917724395624591620 (-128591354599520021309651/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_10 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3476284464398061109939442174495275294258298603017712911287844989122690395347202966884995350554422526131545204109085046412960578417153658068471350874248220230252673742645036722982429902333062134247667557083633137360559561534422118268599331333992708 (-32156084142799850588847/8031250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_11 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3474248896710836635044932844547630387038751547127840464207661938095258765297727464773577309502545275986647346221161950901057478672012393644344322577227817151873330539698746179430769479298391990853158688211471761713828789630583329613035856160485636 (-257098035129116843000253/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_12 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3475021917540285908610460328390966587765943204877324162485650865809737296599441874520066404067224163879478591721676788808266600076485730276127725144386532220260142365202184425200170235053851284480992651626001146358777785485642652542553698877792386 (-257155241510618129314891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_13 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3476376357971964154929255716448236971833707678609483793138711455010844214782466614427909943143493623804884028967837275026176203896967846082531789457593865632813482370125930245576479892654167448004766239222637934656170917999763596184009757554241792 (-257255470676713691364891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_14 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3474494024382038907528966482926194950446394790265579804014053332788844645531876962758938331146010804901100353401126014057309916948520053128358896064843426059024510164303474284577660025467742807197526271145467244450229517576808906691893135226933376 (-514232353641384183613561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_15 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3476558113459123575214091464958668503799781445769139412221072438684807054812210038439106056765580281833927572579898965068820050198702783137330009067881370012114819299357704042056630421683867805782608115888374010167721282757069649928292370280476932 (-514537834716253063074957/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560440_16 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 3475609927016153811923257417805506753259599082994517756612046135948971518911564462244884646776282964290859038084841423758040722509078591854753606768612991115165856129220956673900481685408813957377184821535000241995290531143635089197671733561598082 (-128599378150927432589891/32125000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560440 : ChartTree 95 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560440_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560440_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_2))
          (.leaf leaf_relativeHlawka320Band0BoxCap560440_3))
        (.leaf leaf_relativeHlawka320Band0BoxCap560440_4))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560440_5)
        (.leaf leaf_relativeHlawka320Band0BoxCap560440_6)))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560440_7)
              (.leaf leaf_relativeHlawka320Band0BoxCap560440_8))
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_9))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_10)
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_11)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560440_12))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_13)
            (.leaf leaf_relativeHlawka320Band0BoxCap560440_14))
          (.leaf leaf_relativeHlawka320Band0BoxCap560440_15))
        (.leaf leaf_relativeHlawka320Band0BoxCap560440_16)))

private def supportIndex_relativeHlawka320Band0BoxCap560440 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560440_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560440.support (supportIndex_relativeHlawka320Band0BoxCap560440 0 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560440_through95 : ∀ j : Fin 31, ((model_relativeHlawka320Band0BoxCap560440.support (supportIndex_relativeHlawka320Band0BoxCap560440 64 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560440 : ∀ j, ((model_relativeHlawka320Band0BoxCap560440.support j).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560440 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560440_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560440 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560440_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560440_0_valid : leaf_relativeHlawka320Band0BoxCap560440_0.Valid model_relativeHlawka320Band0BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560440_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_1_valid : leaf_relativeHlawka320Band0BoxCap560440_1.Valid model_relativeHlawka320Band0BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560440_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_2_valid : leaf_relativeHlawka320Band0BoxCap560440_2.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560440_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_3_valid : leaf_relativeHlawka320Band0BoxCap560440_3.Valid model_relativeHlawka320Band0BoxCap560440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560440_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_4_valid : leaf_relativeHlawka320Band0BoxCap560440_4.Valid model_relativeHlawka320Band0BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560440_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_5_valid : leaf_relativeHlawka320Band0BoxCap560440_5.Valid model_relativeHlawka320Band0BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560440_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_6_valid : leaf_relativeHlawka320Band0BoxCap560440_6.Valid model_relativeHlawka320Band0BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560440_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_7_valid : leaf_relativeHlawka320Band0BoxCap560440_7.Valid model_relativeHlawka320Band0BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560440_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_8_valid : leaf_relativeHlawka320Band0BoxCap560440_8.Valid model_relativeHlawka320Band0BoxCap560440 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560440_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_9_valid : leaf_relativeHlawka320Band0BoxCap560440_9.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560440_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_10_valid : leaf_relativeHlawka320Band0BoxCap560440_10.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560440_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_11_valid : leaf_relativeHlawka320Band0BoxCap560440_11.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560440_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_12_valid : leaf_relativeHlawka320Band0BoxCap560440_12.Valid model_relativeHlawka320Band0BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560440_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_13_valid : leaf_relativeHlawka320Band0BoxCap560440_13.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560440_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_14_valid : leaf_relativeHlawka320Band0BoxCap560440_14.Valid model_relativeHlawka320Band0BoxCap560440 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560440_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_15_valid : leaf_relativeHlawka320Band0BoxCap560440_15.Valid model_relativeHlawka320Band0BoxCap560440 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560440_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560440_16_valid : leaf_relativeHlawka320Band0BoxCap560440_16.Valid model_relativeHlawka320Band0BoxCap560440 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560440_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560440 : tree_relativeHlawka320Band0BoxCap560440.Valid model_relativeHlawka320Band0BoxCap560440 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560440_0_valid,leaf_relativeHlawka320Band0BoxCap560440_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_4_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560440_5_valid,leaf_relativeHlawka320Band0BoxCap560440_6_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560440_7_valid,leaf_relativeHlawka320Band0BoxCap560440_8_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560440_10_valid,leaf_relativeHlawka320Band0BoxCap560440_11_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560440_12_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560440_13_valid,leaf_relativeHlawka320Band0BoxCap560440_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560440_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560440 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560440.orders model_relativeHlawka320Band0BoxCap560440.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560440,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560440.orders model_relativeHlawka320Band0BoxCap560440.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560440.orders model_relativeHlawka320Band0BoxCap560440.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560440.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560440_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560440.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560440.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560440,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560440.signs i (model_relativeHlawka320Band0BoxCap560440.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560440 p (257/80 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n64,support_relativeHlawka320Band0BoxCap560440,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560440 valid_relativeHlawka320Band0BoxCap560440
private def cap_relativeHlawka320Band0BoxCap560441_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1443333/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560441_6_valid : cap_relativeHlawka320Band0BoxCap560441_6.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560441_6) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560441 : ChartReplay 64 153 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n64 (by decide) (103/71:ℚ) 2235042814741597230325978068561457106777603259631175494290520015258659841690458719278017894868212843984413361392479698203265161341808167841822407635977711105249187384007679860442436064527697434566079360859488846565790083858889549310156452955883978863701692929820480881579667977032534525694359826109950002383171023765642312207630792005835835353227679397411441693857584214898801978383452136949204350369870365478691047309918485799227541891830755773776779481524518159446161688823779010149868229666708757816986853162521504951073843471275507966380044923790834795540666129882377119296047507613433042125825954086045462499852854396340589007781356269547859938345511176688874684577220934330146006361618354705522097950318734277937394328942271162791985583011806764087405630124605665246039815823638399377003204146713344051649697647521593615623518329774449083077294076095624698886665348274085031264074328265333172683056744067627833764466122383567902161522397625194922456456044560630781925832618587150904558240092143975928579723091022372224412542988195642453656642027180858657884864281098407022719201471381757019921967222066849540418127355165300318778056185675466283277182003155908047163032384793746163890172061112961234850782436337275222614174916969328475421020992487444203265307476861514707565240609314353204801329906092046820155978749731775379920684664475921968914748639657085307564788702258833350798430865781223238893532655192562433282289942682520658530436024935802460703470060510551775612426529860016672074148974971041575802591034771123549946151287261124379416241613958083729811161536343317083843381581331799067245260677770651966637840397063741158291386400656385178484548946823729359567215237622256490643469319088704520443869005296964107947623799392227266116325979332535360477307583592624030812444813161510309231934155726401003655934984527063986923308500256194797986715155475328596585844183392866238614824936891488387901977568569644070757318871768298683743214158918383041336295798683657792959422449917331893869729499248228434274391069567619947964968768345196295632300459456269144252088596678444475730605442254679914148902102616751131932801085254063042729025760665124021232513696035340756533066288600636272473810447242960474531701562253787472660865383143183841813113563954501961159906298458356843203915014523592885309062966051039215943157573054344127723355651392118402745781178460102280242121203846203591643737476070503769190184991998702162832610341100523540224312715725203146412662657937271346035137368773531127870794570445740929946742943959336593926806365063947330652963639780713586904315214443232399847056912068452868179445982512807489547472545221572824492275464109994958793006306371587655726354941601293273758493249351253102566860369605160982478107909019329373802021577114853813000111837297361021921760117247319825042238050297322153193856248237309710241987015512347776927637922576382575380703158028916111827888874622494404331530537982608665611941414071311616971651170923018532376012109916978547952254849034486942131152689617268398386898781731167467011443476458170265915500922591558871985217568480295624028868107081422002264879503640192821578744734102584118416141485216173656547032000179603476809541734137306530567451380991240901870989130921925967569172141504847471073090691925069096382718758023717730400010605234393743564156869700941318370948724885192423137075207526316739102841712885207942813470727820601364512021182049478446259054396161241600842959061400488520971788539350675483318195338023530039521655491955910343258380659125514814608407330252591181046608163361012053168610988272948407453724484924818334353690492226018530143470502560335915672766301636599685218218075828464597828810898835549709219603580270718808670529145764777983723216352626181888322319655200205525454191709758536679663886799505968582397354163361739606152834581553201874083290613493658886897437526230531770547847990445761390122459009127981462478725007894826934342991594815437982551034729873843620688 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560440_0,cap_relativeHlawka320Band0BoxCap560440_1,cap_relativeHlawka320Band0BoxCap560440_2,cap_relativeHlawka320Band0BoxCap560440_7,cap_relativeHlawka320Band0BoxCap560440_5,cap_relativeHlawka320Band0BoxCap560440_4,cap_relativeHlawka320Band0BoxCap560441_6,cap_relativeHlawka320Band0BoxCap560440_3,cap_relativeHlawka320Band0BoxCap560440_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560441_0 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475655535192997767741132120566743770203899044416676065425587741688123953895428617491691957144725892083941103772159589829477078631544788887910021079688939278152903341529655425564512203460904282609280745881649976353914536508104959499305105507348736 (-10288085162225331288193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_1 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475426374290730149667162250516180108745163724888410482965894645013323049128437286377351878972986631124020449261423048477846286595354703874673538136798274004087310926143788239700170969353568215981119598399155373565757051517440775027058840854720768 (-514370339535820865193429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_2 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475021761258697128309812737736924745138615119734928297856283534658079818326549646930678388737300392012875232290228250247149835314847001855902319194433572075248751657166891616489420932482692631591812512827728526177466452450853150940944445965545600 (-514310459881831251693429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_3 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474975475861637706680363092697621007509806492294402635637394203278222216449575980796863163310875065037830553162823582666824631334584250017916327966545434018445310104405404436885332474122765701469844310199159737941494769981777727155893531449184384 (-514303610902103161822383/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_4 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475256053406446559809553780978034890951799862552398818675732322740249075301438268580440194132321919455938147999584484929483654509532915938934408535799749556628063489786082864844736107818360410818547969731642126899504017514800742503404852359065856 (-514345148536557688893429/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_5 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475144259976969914307871782000564374172671689546727555181591402411063378806128902099773951911575606710348322312176676432191638985287625415340344002379211779262812525185430760247834583657773247247120614480866192150021979594344241959427307557482752 (-514328587111163581522383/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_6 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474784004869075142168854198440726301699676939530739762531351733749758865663231602161624852935400198601986736647355817196767970288017431564909087580329566781009541184537446617009820111577748854339971268756794487106814772018310897881690792805417088 (-514275289015923000622383/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_7 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474769340446709170206109112182258895844663637981586336599935660079791084866814710091409527884279852811763053769781951087900034750073620222748864570559723357614932728116614350055896309424833946774084028426271842978125294898158401531940707802517632 (-642841368050322951/160625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_8 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475433250680613781660726292161878469286070364954732426489363525999795728135050129364903855484511183544063547399070894238213725435853590914918099265521246111494072568495573791978577718117575856140139255442286325138814510428304792221563130311471360 (-514371367645895599406571/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_9 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475516679001819060715507976480343750119981719392552430136497163739167881318370009856093336614982422420193788985491480257103130305884265289523686018065193863775919628970084038206959619857150896152053091561184027230717426059687903107237413609140480 (-514383706440309537116727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_10 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474995427811073854104159800625622060407975981729396437479125635471369577546861891322728218524911308786599276608800384691613933536756001652146107745133272316536983710464922780736208564407957634560583466582202679018925759206028974322280586598183040 (-514306559079485468533779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_11 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475204793045493393800228174158752257691434451775705157486512189940593041977711537033814506831335944073701332399029979052360661367060320268071825734186907798700348568644083331311959771539960401066785478397103754520674068523118520922712965062168704 (-514337555235269937633779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_12 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475187810446235312110199698022262886258213866268412652810211671090247294080277220162119225130311581584583508798650828251526106518951893412042447755492592484176611191500216704479660291601014630705236090201850331393496968125460574958502384461541632 (-20573402037510447166193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_13 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474790360320331133676750892546146118512463094224996853067207458728189271995392314846793429863296442895490152913343953041496924785611029328302888163676568510594451436157594484619001145035138645841957790879666127441476859487966616310960965464748290 (-514276217355068171833779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_14 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475444502954969678980207913408846589611650021327950016745005821877937176144477965812650587550687076858610280159593696522494634361473721411732513320026132404366554803285585967447240020416662379128325604367583490558854869125582701661007154321682688 (-257186514837859696594049/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_15 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475194165897491457877214102887265940147804659272710282835285416782921244667863678334204576772436238723121621191960391265581529717934619878001251801627482579991690702309944889966611704413952962121236804438296240145601588030146767647985065402167554 (-25716798883343503298973/6425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_16 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474503323136540843962451851449330866098331887165702448487947049246815628437046806487072941150529862785951392758139116161876283717754449022856061565770667483847618884290457303895648007157724112447618944505613633311051205343990493661659520500838530 (-257116869400220821248339/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_17 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3476115367719552508919032996753158017668806337723284837084842188536800034940676793041035475229867041378263706712008610473382988044834906456124914342244346189756984292124048274602169828642780365463102857181484060368645101744687512350758680843120901 (-514472322411298806425043/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_18 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3461781064161783006976101385973586819766483211303967145260478386409485757627356847359930848280155227609763555924877988167601685972565762907727563113155930218119153804165176370349127376965533974589072230204983736457014223944873836580956806605742210 (-10247016228552480747/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_19 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3474231862017715281755429978773235717212851874204366523074872609728534816758412569496339349668216330590980191979458205832698657975898440840109324829856627651852551195306246747283449531224787247518808058082012399145482366280782701463489701976076549 (-257096777362253014109193/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_20 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3475113602738737854570414775238396168338457677264278532363574334572895464049440312880308818165011370530456482300833123502693748620649669328044228096588521342225243853468768469232284244773156498187205377107301352457778043146811813513119034946220293 (-128581012108581027572921/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560441_21 : ReplayLeaf 153 9 := (decodeReplayLeaf 16 3470622356408085744444158897156411398530372629997949659653733568984517185805595609066654219248564374874002618640514378563404901105786102788224466238623342821346270393129970901807887686499084752839998590609574460146418070739582625645691520807604354 (-256829666759431990314891/64250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560441 : ChartTree 153 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_7))))
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_9))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_11)))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560441_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560441_16))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560441_17)
        (.leaf leaf_relativeHlawka320Band0BoxCap560441_18))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560441_19)
          (.leaf leaf_relativeHlawka320Band0BoxCap560441_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap560441_21)))

private def supportIndex_relativeHlawka320Band0BoxCap560441 {n : ℕ} (start : ℕ) (h : start+n≤153)
    (j : Fin n) : Fin 153 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560441_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560441.support (supportIndex_relativeHlawka320Band0BoxCap560441 0 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560441_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560441.support (supportIndex_relativeHlawka320Band0BoxCap560441 64 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560441_through153 : ∀ j : Fin 25, ((model_relativeHlawka320Band0BoxCap560441.support (supportIndex_relativeHlawka320Band0BoxCap560441 128 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560441 : ∀ j, ((model_relativeHlawka320Band0BoxCap560441.support j).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560441 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560441_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560441 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560441_through128 a
    rwa [hEq] at hValid
  by_cases ht153 : j.val<153
  · let a : Fin 25 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560441 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560441_through153 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560441_0_valid : leaf_relativeHlawka320Band0BoxCap560441_0.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_1_valid : leaf_relativeHlawka320Band0BoxCap560441_1.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_2_valid : leaf_relativeHlawka320Band0BoxCap560441_2.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_3_valid : leaf_relativeHlawka320Band0BoxCap560441_3.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_4_valid : leaf_relativeHlawka320Band0BoxCap560441_4.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_5_valid : leaf_relativeHlawka320Band0BoxCap560441_5.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_6_valid : leaf_relativeHlawka320Band0BoxCap560441_6.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_7_valid : leaf_relativeHlawka320Band0BoxCap560441_7.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_8_valid : leaf_relativeHlawka320Band0BoxCap560441_8.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_9_valid : leaf_relativeHlawka320Band0BoxCap560441_9.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_10_valid : leaf_relativeHlawka320Band0BoxCap560441_10.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_11_valid : leaf_relativeHlawka320Band0BoxCap560441_11.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_12_valid : leaf_relativeHlawka320Band0BoxCap560441_12.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560441_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_13_valid : leaf_relativeHlawka320Band0BoxCap560441_13.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560441_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_14_valid : leaf_relativeHlawka320Band0BoxCap560441_14.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560441_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_15_valid : leaf_relativeHlawka320Band0BoxCap560441_15.Valid model_relativeHlawka320Band0BoxCap560441 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560441_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_16_valid : leaf_relativeHlawka320Band0BoxCap560441_16.Valid model_relativeHlawka320Band0BoxCap560441 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560441_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_17_valid : leaf_relativeHlawka320Band0BoxCap560441_17.Valid model_relativeHlawka320Band0BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560441_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_18_valid : leaf_relativeHlawka320Band0BoxCap560441_18.Valid model_relativeHlawka320Band0BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560441_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_19_valid : leaf_relativeHlawka320Band0BoxCap560441_19.Valid model_relativeHlawka320Band0BoxCap560441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560441_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_20_valid : leaf_relativeHlawka320Band0BoxCap560441_20.Valid model_relativeHlawka320Band0BoxCap560441 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560441_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560441_21_valid : leaf_relativeHlawka320Band0BoxCap560441_21.Valid model_relativeHlawka320Band0BoxCap560441 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560441) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560441_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560441 : tree_relativeHlawka320Band0BoxCap560441.Valid model_relativeHlawka320Band0BoxCap560441 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560441_0_valid,leaf_relativeHlawka320Band0BoxCap560441_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560441_2_valid,leaf_relativeHlawka320Band0BoxCap560441_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560441_4_valid,leaf_relativeHlawka320Band0BoxCap560441_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560441_6_valid,leaf_relativeHlawka320Band0BoxCap560441_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560441_8_valid,leaf_relativeHlawka320Band0BoxCap560441_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560441_10_valid,leaf_relativeHlawka320Band0BoxCap560441_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560441_12_valid,leaf_relativeHlawka320Band0BoxCap560441_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560441_14_valid,leaf_relativeHlawka320Band0BoxCap560441_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560441_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560441_17_valid,leaf_relativeHlawka320Band0BoxCap560441_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560441_19_valid,leaf_relativeHlawka320Band0BoxCap560441_20_valid⟩,leaf_relativeHlawka320Band0BoxCap560441_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560441 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560441.orders model_relativeHlawka320Band0BoxCap560441.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560441,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560441.orders model_relativeHlawka320Band0BoxCap560441.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560441.orders model_relativeHlawka320Band0BoxCap560441.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560441.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560440_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560441_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560440_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560441.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560441.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560441,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560441.signs i (model_relativeHlawka320Band0BoxCap560441.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560441 p (257/80 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n64,support_relativeHlawka320Band0BoxCap560441,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560441 valid_relativeHlawka320Band0BoxCap560441
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (257/80 : ℝ)≤p) (hb : p≤(103/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560440 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560441 p ha hb X h he ht

#print axioms solution
