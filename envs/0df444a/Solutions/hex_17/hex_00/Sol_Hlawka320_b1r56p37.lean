-- Prove2me | solution 1 for Hlawka320.b1r56p37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:09:11.554617+00:00
-- url     : https://prove2.me/submissions/9e26ed15-31a4-4e63-b1c4-fd33369a496a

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

def gridExponentsRelative131d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112658485604, 10112658485607), (10225701506607, 10225701506610), (10339127402409, 10339127402412),
  (10452934532226, 10452934532229), (10567121274702, 10567121274705), (10681686027537, 10681686027540), (10796627207121, 10796627207124),
  (10911943248178, 10911943248181), (11027632603423, 11027632603426), (11143693743223, 11143693743226), (11260125155267, 11260125155270),
  (11376925344253, 11376925344256), (11494092831569, 11494092831572), (11611626154994, 11611626154997), (11729523868401, 11729523868404),
  (11847784541467, 11847784541470), (11966406759393, 11966406759396), (12085389122630, 12085389122633), (12204730246610, 12204730246613),
  (12324428761483, 12324428761486), (12444483311866, 12444483311869), (12564892556591, 12564892556594), (12685655168463, 12685655168466),
  (12806769834023, 12806769834026), (12928235253315, 12928235253318), (13050050139661, 13050050139664), (13172213219439, 13172213219442),
  (13294723231870, 13294723231873), (13417578928800, 13417578928803), (13540779074502, 13540779074505), (13664322445469, 13664322445472),
  (13788207830218, 13788207830221), (13912434029098, 13912434029101), (14036999854103, 14036999854106), (14161904128685, 14161904128688),
  (14287145687573, 14287145687576), (14412723376601, 14412723376604), (14538636052532, 14538636052535), (14664882582891, 14664882582894),
  (14791461845797, 14791461845800), (14918372729805, 14918372729808), (15045614133744, 15045614133747), (15173184966568, 15173184966571),
  (15301084147195, 15301084147198), (15429310604367, 15429310604370), (15557863276501, 15557863276504), (15686741111545, 15686741111548),
  (15815943066841, 15815943066844), (15945468108986, 15945468108989), (16075315213700, 16075315213703), (16205483365694, 16205483365697),
  (16335971558540, 16335971558543), (16466778794546, 16466778794549), (16597904084630, 16597904084633), (16729346448205, 16729346448208),
  (16861104913051, 16861104913054), (16993178515206, 16993178515209), (17125566298847, 17125566298850), (17258267316181, 17258267316184),
  (17391280627332, 17391280627335), (17524605300235, 17524605300238), (17658240410529, 17658240410532), (17792185041455, 17792185041458),
  (17926438283750, 17926438283753), (18060999235552, 18060999235555), (18195867002297, 18195867002300), (18331040696627, 18331040696630),
  (18466519438290, 18466519438293), (18602302354053, 18602302354056), (18738388577606, 18738388577609), (18874777249474, 18874777249477),
  (19011467516930, 19011467516933), (19148458533907, 19148458533910), (19285749460913, 19285749460916), (19423339464950, 19423339464953),
  (19561227719428, 19561227719431), (19699413404088, 19699413404091), (19837895704921, 19837895704924), (19976673814092, 19976673814095),
  (20115746929860, 20115746929863), (20255114256507, 20255114256510), (20394775004261, 20394775004264), (20534728389226, 20534728389229),
  (20674973633309, 20674973633312), (20815509964150, 20815509964153), (20956336615054, 20956336615057), (21097452824920, 21097452824923),
  (21238857838180, 21238857838183), (21380550904727, 21380550904730), (21522531279856, 21522531279859), (21664798224196, 21664798224199),
  (21807351003652, 21807351003655), (21950188889338, 21950188889341), (22093311157522, 22093311157525), (22236717089564, 22236717089567),
  (22380405971857, 22380405971860), (22524377095771, 22524377095774), (22668629757593, 22668629757596), (22813163258477, 22813163258480),
  (22957976904383, 22957976904386), (23103070006028, 23103070006031), (23248441878828, 23248441878831), (23394091842850, 23394091842853),
  (23540019222758, 23540019222761), (23686223347761, 23686223347764), (23832703551568, 23832703551571), (23979459172332, 23979459172335),
  (24126489552607, 24126489552610), (24273794039298, 24273794039301), (24421371983613, 24421371983616), (24569222741019, 24569222741022),
  (24717345671194, 24717345671197), (24865740137984, 24865740137987), (25014405509358, 25014405509361), (25163341157362, 25163341157365),
  (25312546458081, 25312546458084), (25462020791593, 25462020791596), (25611763541925, 25611763541928), (25761774097020, 25761774097023),
  (25912051848687, 25912051848690), (26062596192566, 26062596192569), (26213406528089, 26213406528092), (26364482258440, 26364482258443),
  (26515822790515, 26515822790518), (26667427534888, 26667427534891), (26819295905769, 26819295905772), (26971427320972, 26971427320975),
  (27123821201876, 27123821201879)
]

def supportGridRelative131d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative131d40n128[i.val]!⟩

theorem supportGridValidRelative131d40n128 : supportGridRelative131d40n128.Valid (131/91:ℚ) (131/91:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (523/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1181065002817/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (408149300463/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6181065002817/5000000000000 : ℝ) ^ (523/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6181065002817/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(523/160:ℚ)) ⟨6181065002817, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6997363603743/5000000000000 : ℝ) ^ (523/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6997363603743/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(523/160:ℚ)) ⟨6997363603743, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (523/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(807515101/679900000:ℚ),(765261117/339950000:ℚ),(71317/100000:ℚ),(1181065002817/5000000000000:ℚ),(408149300463/2500000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560370_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(273253/100000000:ℚ),(273253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_0_valid : cap_relativeHlawka320Band1BoxCap560370_0.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_0) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(498701017553/500000000000:ℚ),(18813/800000:ℚ),(273041/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_1_valid : cap_relativeHlawka320Band1BoxCap560370_1.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_1) (p:=(523/160:ℚ)) (caps:=![⟨(11169265257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(11169265257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1312439/100000000:ℚ),(273253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_2_valid : cap_relativeHlawka320Band1BoxCap560370_2.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_2) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(11169265257/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(498701017553/500000000000:ℚ),(273041/100000000:ℚ),(18813/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_3_valid : cap_relativeHlawka320Band1BoxCap560370_3.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_3) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(497404166303/500000000000:ℚ),(1174907/50000000:ℚ),(1174907/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_4_valid : cap_relativeHlawka320Band1BoxCap560370_4.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_4) (p:=(523/160:ℚ)) (caps:=![⟨(11169265257/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1312439/100000000:ℚ),(1312439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_5_valid : cap_relativeHlawka320Band1BoxCap560370_5.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_5) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560370_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(3989608139/4000000000:ℚ),(327857/25000000:ℚ),(18813/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560370_6_valid : cap_relativeHlawka320Band1BoxCap560370_6.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560370_6) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(11169265257/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560370 : ChartReplay 128 122 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 71955991656494069935020611241063141783923193971218437279904252130813100197754102375487787110818304513307256691645986142201192001650050180929596474673998832685340064740538559844447942756182774246898547334697438005952896142342954750140134677334347309028423710584471448944607479075203558185415324700351026600370409488199581334310834028840031982003845512427007167601773858401143913785198357974212425215585279385553656694750703639145055313936768276274381740100396511203945970481489853989644477328066760442573302090777100239738827572214831876843947943783319621764290791496340831876372970138533118878569980815099089398088515542539708219896951931961675615325629881897007772897136220696773592637380237157974131043782314231243312720810327879165315315164517519779271338429277904676168597357557042131211343422631111317996633997326349179644425640293633541561444102938629663359295124077908967853846824707219352961359980854966065896567138417880734098577674086245468425022344549464910310392807522503581187411862289496336597767494304678573922801621574772967910964651566520235961400980680732826485610317560859111256763255825549026854588274955457010975233506275396686251187363694451136215426740722240921142198641608556929664596867148005366290561079450093642475838239133986381586761027645044890165815524818665531889351504856800075420209564405274092974003449127684024524736361075147783357780139217484153033520823559806094869185595161404521525747693961048528899605131229855234040099877863978715001121154743386335859896579667527475949330708772438497987207149269860856205826539606236473004689126748706114624519024457684857606181344599987528035417798848423644447815477439851390308540431361567905503672899393785007751663121296470038617197235447648463668210618854937359102274932707052721649086003725586668644841729260870165196970755265038162414954579766462032478966620128777852825545889820508011578401133413902607049709723725618235931551760004318063944901782815902117001147021710134886664019855735893658117738036425412381117420561954955115664543383147499755747578052135547874194444130845134484646761788636790425348386006849401647974364046961847790075536628314696311627171832260022377560845998228700426715028989541296185328665323685955354500601635685687963960571049465764373571348847371100310677517136444854285367995988164482586194980541760269697357031605525010854236309420514978898615954956771953255076291772957882835004587057422954237434528669995943466928767205387361361144526256752877897542159410120915265669613491092342279469633533370137073046498649967036769224776910114070621468533392206159995366121036178965753637910386507030804022486506579212433321844497359840952286710336677241247105544054065142552852554360931118479343836558843178154970158217375605736051140558444128617222488667006856514114874713705936121525080237880935267365363313039079843062009975010854714665771550189531777815448810701925158554340402435125495341854398152964465962209205411939064297162287444013120103443980177053983036969283910465491457560899309470463618311867257811809762468691172903651494132636591329919481350647484264916330134878643643192625350091497065913500147092671211516764288866807884935222888012092 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560370_0,cap_relativeHlawka320Band1BoxCap560370_1,cap_relativeHlawka320Band1BoxCap560370_2,cap_relativeHlawka320Band1BoxCap560370_3,cap_relativeHlawka320Band1BoxCap560370_4,cap_relativeHlawka320Band1BoxCap560370_5,cap_relativeHlawka320Band1BoxCap560370_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560370_0 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580579893973058673597485158474835617764002775511863330038505008393345179737201794750330813867585844819431451583125276604732905689838002769678703665686550014417540654816721636568714183667337752421095037329676105637925051548902578353255462964654336 (-14019519326713439851667217/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_1 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580466563774631466363478837378792825135390887958259888021573236780749829221854495402070493243687201155580959345575221546284089991654058497651596786961519445278051605794361120269585955553627863257079834496823242554632220834342091859418682241466496 (-7009537697641866964569261/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_2 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582447250577442094188997179877087763946860225835892691435840075745923993691452042227290929943844220453840495552282704693418849920218542314903143104949383764616437473600642185817852625164779212806102081769868650736635224306484779003037361570193539 (-14026830393452964000689079/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_3 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580566037005565664217848889667255510413485578527697661397042073273876589081914816487696595923299978461262890830780023831276724399182054750974578945770340401601505316895485825139527545165057556055427001942783680406296766846491802658724969476878592 (-7009732255496908577897409/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_4 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580456457565256270974232171840767163923107282182182321608514802114620450345359453021413955763459879524574982349883381117456983754270301758885343636344267324019587838550974834686234274293794585159595543947513875115600909325701299090338849982541952 (-14019036090659935910872419/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_5 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582475954295821150216932070601336965715257018778364397222455407175308510871317532232643888266262406203592553988994159783471098681800748853203661479994569032248962981321385918623153773208245766556551912937338255898070928176765833703942433097355395 (-701347145069980574959167/169975000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_6 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582382680234554547247665993920614974869976664509266612618260457975206418265870945622329339039980510115974537214212300700854728497332608624679097569012191306821299047659141501640120926386723979144102490244327135218411408786274343879389747690131585 (-7013288978591536570880739/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_7 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582399115848254113463768165030341275663040605940881024742634428843925058027249584502244899573068534395844520753195965548046527959057661195703905726753456901229781292555129244970822533931262632859116419631332140379283291310036493338045630762184833 (-14026641945504486571139079/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_8 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580644490362877123324103055223640692978550188203967471036489647545721641841997412175216453109010988000618396365347300431537904453521431720105948418799123055536604443408835901328422452586567525802535785465151033002437500924776381726791603421540612 (-14019771892160197845155739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_9 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580685175669690634450090617175320927949059898010565559931338340638605208963441604069007779926575772773206756191587370062010450536180254477996023389046303256794142738446932416220166406951061193018659100975495790436587018200120463779809716957442308 (-70099656009135460941/16997500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_10 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580960387546635188743857153775604382116805661399267022791218310280763999372572208745817153163014731637651546319583904717438436398225034795018776232622875123850932005302699836174263467282786077567688937249392066358293302050350227963670415393517828 (-701050446455856263647917/169975000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_11 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3580933689441971997452616372585700893567747101348847446429206002062426151166803762205703028021813758014299856450039119814670516535131347110379366341376989897403424336017711435065861029716342786610458983568863264447982449778584801500672416353972484 (-560836173925287008949/135980000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_12 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3573981945785587172022842839505637492457349851142505044862985509589078986949498467024609378809140589457598495020773869468319829086883435488611692344311713885375495087659200218966658333006668915050370084484499879303354492201191747202888220387930373 (-13993685252514059430305739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_13 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582011172852304432298226332958726271963763777385589965187192339226016123229716155938926579071223536434183381770743637338672942141369970317830655780244864445931735442026841008197112297743884586225158657261265489009528949289057554266796019774742659 (-14025123071911043024705739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_14 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3582454726046747111718456742491795276155550849766994541456807090736489696764885818835660449177351227419835633588946193815626895095035150481505465049289458671761416006257457571199254627434368731759782437139259895360677454350173839398136525183086854 (-2805371915387908742979/679900000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560370_15 : ReplayLeaf 122 7 := (decodeReplayLeaf 16 3572908681978138484474082832705422339815497775464696521007846814397215933401805374047428155840137648643414085180563855134375667893124311759991904487299275899379727179487891364143256274561353047005018176799536873034615769224135533687264619951911173 (-13989482770887467023453239/3399500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560370 : ChartTree 122 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560370_2))
          (.split 2 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560370_5)))
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560370_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560370_7))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560370_11)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560370_12))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560370_13)
        (.leaf leaf_relativeHlawka320Band1BoxCap560370_14))
      (.leaf leaf_relativeHlawka320Band1BoxCap560370_15))

private def supportIndex_relativeHlawka320Band1BoxCap560370 {n : ℕ} (start : ℕ) (h : start+n≤122)
    (j : Fin n) : Fin 122 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560370_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560370.support (supportIndex_relativeHlawka320Band1BoxCap560370 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560370_through122 : ∀ j : Fin 58, ((model_relativeHlawka320Band1BoxCap560370.support (supportIndex_relativeHlawka320Band1BoxCap560370 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560370 : ∀ j, ((model_relativeHlawka320Band1BoxCap560370.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560370 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560370_through64 a
    rwa [hEq] at hValid
  by_cases ht122 : j.val<122
  · let a : Fin 58 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560370 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560370_through122 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560370_0_valid : leaf_relativeHlawka320Band1BoxCap560370_0.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560370_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_1_valid : leaf_relativeHlawka320Band1BoxCap560370_1.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560370_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_2_valid : leaf_relativeHlawka320Band1BoxCap560370_2.Valid model_relativeHlawka320Band1BoxCap560370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560370_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_3_valid : leaf_relativeHlawka320Band1BoxCap560370_3.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560370_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_4_valid : leaf_relativeHlawka320Band1BoxCap560370_4.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560370_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_5_valid : leaf_relativeHlawka320Band1BoxCap560370_5.Valid model_relativeHlawka320Band1BoxCap560370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560370_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_6_valid : leaf_relativeHlawka320Band1BoxCap560370_6.Valid model_relativeHlawka320Band1BoxCap560370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560370_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_7_valid : leaf_relativeHlawka320Band1BoxCap560370_7.Valid model_relativeHlawka320Band1BoxCap560370 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560370_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_8_valid : leaf_relativeHlawka320Band1BoxCap560370_8.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560370_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_9_valid : leaf_relativeHlawka320Band1BoxCap560370_9.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560370_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_10_valid : leaf_relativeHlawka320Band1BoxCap560370_10.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560370_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_11_valid : leaf_relativeHlawka320Band1BoxCap560370_11.Valid model_relativeHlawka320Band1BoxCap560370 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560370_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_12_valid : leaf_relativeHlawka320Band1BoxCap560370_12.Valid model_relativeHlawka320Band1BoxCap560370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560370_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_13_valid : leaf_relativeHlawka320Band1BoxCap560370_13.Valid model_relativeHlawka320Band1BoxCap560370 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560370_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_14_valid : leaf_relativeHlawka320Band1BoxCap560370_14.Valid model_relativeHlawka320Band1BoxCap560370 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560370_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560370_15_valid : leaf_relativeHlawka320Band1BoxCap560370_15.Valid model_relativeHlawka320Band1BoxCap560370 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560370) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560370_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560370 : tree_relativeHlawka320Band1BoxCap560370.Valid model_relativeHlawka320Band1BoxCap560370 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560370_0_valid,leaf_relativeHlawka320Band1BoxCap560370_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560370_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560370_3_valid,leaf_relativeHlawka320Band1BoxCap560370_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560370_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560370_6_valid,leaf_relativeHlawka320Band1BoxCap560370_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560370_8_valid,leaf_relativeHlawka320Band1BoxCap560370_9_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560370_10_valid,leaf_relativeHlawka320Band1BoxCap560370_11_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560370_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560370_13_valid,leaf_relativeHlawka320Band1BoxCap560370_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560370_15_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560370 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560370.orders model_relativeHlawka320Band1BoxCap560370.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560370,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560370.orders model_relativeHlawka320Band1BoxCap560370.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560370.orders model_relativeHlawka320Band1BoxCap560370.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560370.caps j).Valid (523/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560370_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_6_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560370.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560370.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560370,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560370.signs i (model_relativeHlawka320Band1BoxCap560370.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560370 p (523/160 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560370,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560370 valid_relativeHlawka320Band1BoxCap560370
private def cap_relativeHlawka320Band1BoxCap560371_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(273253/100000000:ℚ),(1312439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560371_1_valid : cap_relativeHlawka320Band1BoxCap560371_1.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560371_1) (p:=(523/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560371_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3989608139/4000000000:ℚ),(18813/800000:ℚ),(327857/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560371_7_valid : cap_relativeHlawka320Band1BoxCap560371_7.Valid (523/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560371_7) (p:=(523/160:ℚ)) (caps:=![⟨(11169265257/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11169265257/10000000000000:ℚ),(5382529363/500000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5382529363/500000000000:ℚ),(5382529363/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560371 : ChartReplay 128 85 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 18234963291326206386560724266061147315297883122874515197471316965352463181167441483857443819210476453944876705001534895009051822390354159030767109725354485066119384962655899574589296540207302930100846782102038765033279415808164907772114682888738053450272956536253401199227192497567162815742335507340428790176454630483547266743340553143539664995743459894682335522442221730635267371193410579009377921046933966376437264432833813337313748913988918713587282393049049898686236600504106685302994209745857406613336912922855762568594848685303076092173934749506357158619088747647754964680876795770254856490967407991481548506222617640240490450311072319069223507293879692237042455357193787907901921075041909510655062089884756029612641201555240903647465712346474972745055018645026792072658513232751298208680101437618515286095400698643750364736911772550991144861531164659042332412003798580988098824686625598373611825111733129841217217367129139985098016348400292555069948167032326793170275666669162962520679907099733760519359236525063944086623434395483781124966807725091012815327656897482619188404200058673433636991780847594594754613247123222378185886471941702363660492121766413821141458268936020097713228361533438057134905044680154899178559144357747633741455123761935206530120063105302818132995131956924724628518195422304928938367935630398780894536570621955822813150378095458914275826722467633217664242309115842509623506767480937766402608462680327763105162173587216831243855937415869149968105119752997095631572785790616167644891694244631239010089535254582771628652403380144070714570432054026969430349538827552869517332593603039629376014880568113064088737403434182766197523155769671710160870557115722062018171747894437275763448356824494137048013441563926520256196662630177882507614297876763004646695234929342540724459309383022715100800297238517312013476353084812928966503314258693169025881873846530587771529307308350476987575732652553589634750481026092010312375476851871054546701760998701035710245683912958267953793399023632560327963644066448916880500358163731538688785756318940391444777465094622083864763558631429215462969194852207676850819531581227436201596691640961432219130626481946331745564527124556365508644944 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560370_0,cap_relativeHlawka320Band1BoxCap560371_1,cap_relativeHlawka320Band1BoxCap560370_1,cap_relativeHlawka320Band1BoxCap560370_2,cap_relativeHlawka320Band1BoxCap560370_3,cap_relativeHlawka320Band1BoxCap560370_6,cap_relativeHlawka320Band1BoxCap560370_5,cap_relativeHlawka320Band1BoxCap560371_7,cap_relativeHlawka320Band1BoxCap560370_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560371_0 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3581817331588985411300274829395215955857581160180708968520150991428834867490984375912897247037630239818713133262658866044750123245044821166859657571232684749939916585374850909415708570810199207656032035838387041025666699177529282048842074131886336 (-70121821095602152863/16997500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_1 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3580892509243463056978895362851653790712373065154515432910200069657499446410865240580326330465071342164559182143688166098634385509091604969292142621427171309006818819702289554001167994073880067760251555128358709721513469475346256350359964324458624 (-7010371542454445971322409/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_2 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3579711827891009633345244564565573835497600647390940782251304238224294441738112815056133765598117511811855476005614862230414155688817223427960623056827517199947071304834075840918893317831634510819720365976701852985165324144814973410454832049910019 (-14016120527811959900505739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_3 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3576039418942100854948628757970841420350821389111010985177278473555049922650192027370020644044348127254907880646879898623019430499258984986062033539786604077244930430488044375423338096745063652739444120972344999114754377481605464074133231796285570 (-5600696402818424802061/1359800000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_4 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3582454986516060947398285766762928817638030236769619213010029402356533733834130609078472789757083702371384378195912053894187139446605422184766857983722523945306774538788158123787729892932364279165164608710494093099619485036029301584118740460597510 (-7013430407052150547081989/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_5 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3581439807365586853524654510174835156628959165838635676146026712246436330398551425103239543627666398424352604365707719934922453203198297652440686230276540784252695229320608245467547145957166032288022003052168533717474531675808049031696267387957504 (-7011443107809992735127591/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_6 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3580003267006202718299397493524117937301465511725399416430777748797671522650446584635470082106504340608821300176836372513399103381582110415758679061875387883360327231792105311225818153588714291640748150780161324052989736728030412217685784794144896 (-14017261456837792831255739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_7 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3581086168178261390853162092519700584762168792828136368932286952491803658912421312604376884979885369941900396006856340572170899967923035141309577341976645731657405649376972316323253519319512550127486031244271310960726713700092852167197597632655619 (-14021501330364172635555739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_8 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3581739138700987948655082635590077801450036940032335867314637942522044646122995238991411832988757672761016241492667161015578526319526096100849531678845531072684664619027464982479210214839285299991759795036403747784644919241646899328499758657532163 (-14024057908607277111564079/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_9 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3580129021590897845373209926842179495722039140834104726536721326903801651550386966965078214061859424305599679418252554115305965733945202421323250466246184136032255004781967369499858367253509941139826170640690351539513099217349224205198671915086083 (-14017753484055352932039079/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_10 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3582088428050772394799271487307502959239529757783596413671104965925594341541737375074031952768455239692123336330998362229182183916912225307161412494619589612264750968972283194400505339473675240689879278305804825008317424022039255797256640105197698 (-5610170297181959217421/1359800000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_11 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3581941262888484462869514855550323995978183449041264841813400713100427771428092071798972863796246624426451341202902696645567350333187109548360557014548538607204185695647533385585927456071818662339786407459075451477697359710522155618887207426814208 (-3506212335067565043/849875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_12 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3580346383233251639909854796135743220934408245304080698139781807973403369470914585049621293800928735499931497323681941323727294199746577999479669585665530819871868988783834950827266042793885505090631959059011690258938007027087425113902555372769408 (-280372091492492090451/67990000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_13 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3582299069584829743088831630447607783060971885275949854876548602479904201813280421752828238190917957115475754853547174153166079304260250269422189476709044059143141670184806528150127010837028348448710246464533741870459732683318038682331675579478275 (-350656258732777625530271/84987500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560371_14 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3582049175325184905265476950819808004165674150856699387408295860930378976342795977912376049839817721756443609298205721431516410863277798375945913512909101786117339032068894454188212581949189127240643369072610190563019841808332623505849946008092802 (-140252720753690975727/33995000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560371 : ChartTree 85 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560371_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560371_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560371_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560371_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560371_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560371_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560371_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560371_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560371_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560371 {n : ℕ} (start : ℕ) (h : start+n≤85)
    (j : Fin n) : Fin 85 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560371_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560371.support (supportIndex_relativeHlawka320Band1BoxCap560371 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560371_through85 : ∀ j : Fin 21, ((model_relativeHlawka320Band1BoxCap560371.support (supportIndex_relativeHlawka320Band1BoxCap560371 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560371 : ∀ j, ((model_relativeHlawka320Band1BoxCap560371.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560371 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560371_through64 a
    rwa [hEq] at hValid
  by_cases ht85 : j.val<85
  · let a : Fin 21 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560371 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560371_through85 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560371_0_valid : leaf_relativeHlawka320Band1BoxCap560371_0.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560371_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_1_valid : leaf_relativeHlawka320Band1BoxCap560371_1.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560371_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_2_valid : leaf_relativeHlawka320Band1BoxCap560371_2.Valid model_relativeHlawka320Band1BoxCap560371 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560371_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_3_valid : leaf_relativeHlawka320Band1BoxCap560371_3.Valid model_relativeHlawka320Band1BoxCap560371 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560371_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_4_valid : leaf_relativeHlawka320Band1BoxCap560371_4.Valid model_relativeHlawka320Band1BoxCap560371 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560371_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_5_valid : leaf_relativeHlawka320Band1BoxCap560371_5.Valid model_relativeHlawka320Band1BoxCap560371 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560371_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_6_valid : leaf_relativeHlawka320Band1BoxCap560371_6.Valid model_relativeHlawka320Band1BoxCap560371 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560371_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_7_valid : leaf_relativeHlawka320Band1BoxCap560371_7.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560371_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_8_valid : leaf_relativeHlawka320Band1BoxCap560371_8.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560371_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_9_valid : leaf_relativeHlawka320Band1BoxCap560371_9.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560371_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_10_valid : leaf_relativeHlawka320Band1BoxCap560371_10.Valid model_relativeHlawka320Band1BoxCap560371 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560371_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_11_valid : leaf_relativeHlawka320Band1BoxCap560371_11.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560371_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_12_valid : leaf_relativeHlawka320Band1BoxCap560371_12.Valid model_relativeHlawka320Band1BoxCap560371 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560371_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_13_valid : leaf_relativeHlawka320Band1BoxCap560371_13.Valid model_relativeHlawka320Band1BoxCap560371 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560371_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560371_14_valid : leaf_relativeHlawka320Band1BoxCap560371_14.Valid model_relativeHlawka320Band1BoxCap560371 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560371) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560371_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560371 : tree_relativeHlawka320Band1BoxCap560371.Valid model_relativeHlawka320Band1BoxCap560371 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560371_0_valid,leaf_relativeHlawka320Band1BoxCap560371_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560371_5_valid,leaf_relativeHlawka320Band1BoxCap560371_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560371_8_valid,leaf_relativeHlawka320Band1BoxCap560371_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560371_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560371_11_valid,leaf_relativeHlawka320Band1BoxCap560371_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560371_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560371 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560371.orders model_relativeHlawka320Band1BoxCap560371.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560371,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560371.orders model_relativeHlawka320Band1BoxCap560371.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560371.orders model_relativeHlawka320Band1BoxCap560371.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560371.caps j).Valid (523/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560370_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560371_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560371_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560371.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560371.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560371,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560371.signs i (model_relativeHlawka320Band1BoxCap560371.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560371 p (523/160 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560371,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560371 valid_relativeHlawka320Band1BoxCap560371
private def model_relativeHlawka320Band1BoxCap560372 : ChartReplay 128 126 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative131d40n128 (by decide) (131/91:ℚ) 5209733702082563508034972713287287669520766660156674761488802565635743377905456359082365472143204562795043906524498376085368791576798582974312263524766754657394952106839744034434764547716830093868306414805160457261210238591264260697630104060327015107993688206408362517086813646240135852392611417789941043612430727591641920246377966734865073720559330528627999550000178882865575897602751688215130651969216433833595666099168384117964581021272976651812241108139398570483336920237906581684567639479296053202246464016158261014966419614074408958789129382631863156893820267120318098558372367769669877886057010017735071838452635548746899059668115008224700073015941712300090865567361621951898954242702185524698767378474200208409046664097609024907760841175683406905682983253466805052127630668533991253031286699852046286144731371781818131727593924751260005320526285563848751012276885320018302911547333054960964563202198039289521458090558484211088486869904956400080112301733688523677124390994116413684714764768846978113287464247317507774499665760284755561361851478943506991226597009037903068918785698853242879419524328294394641842381201877811569356277979471565488540576264591382821912372849075070739432674501919115731891150017384767776097954195582757884018426219157850898846096143986499498011268963265956626377816817298235764300748538255223991973640773554792158321395565292592908445261934641345815279949494890478149530143712034340880755052049728523048614948267839302445570561453232784720711617375248589645550031104955134219546922235302019452709793821589334077389718325083291575356731351526829327318718817633160048932821781412381148112110194755805291088023844519574549008119883018355573291646336906760668604137669219223803096560102845710137603621429050010124218968681017468317018953204616160299881011526837091502180561780684244305881226592705896710550441294675016823688009190711321115880885147990408142160646228022193804282955867722044992920533524145611236807055984053228532841993560610998896401647203946711912306879818703250440608116057280947267699185493972204329965390415055248561785191882276732275329572671304689633973619527991816337927423067386178001512878042267438131338074631481641619360818731381537874979147015483285354712852416939003189158849253825790122820495699168541828377820909719532407077849578728071274177213254697428647056982155792441805217971347515350557104574866672363586395259972053844043316252496569436678243690549740065257234249456591725536853508952569972014084512827783754637177731261418829178243202470769437591528102260222075207052837852099122717908728796031122066107433955345764363442224104019255912962196881540813681927452512276064000132523121437264205596885916835082794014848301669126789367852642494683972357613047287734045104770597795091415098520954168610964358699236312522409915341145222129409098178022481872358600094078294178437169870271922836577151665655572274086694100870392146571908458654749442983686044008299658291709275812558388853196312233593925759903495839833421375855214440200126422238604336652407700804507774829541748043119236959814734209492431569365661841658269213694570294310195584250569542391856019472164648979950372636147588343982368676523698887855228968741109064106454317786491009072868179183220985599353789041389136522764776052839304 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560370_0,cap_relativeHlawka320Band1BoxCap560370_3,cap_relativeHlawka320Band1BoxCap560370_1,cap_relativeHlawka320Band1BoxCap560371_1,cap_relativeHlawka320Band1BoxCap560370_2,cap_relativeHlawka320Band1BoxCap560370_4,cap_relativeHlawka320Band1BoxCap560370_6,cap_relativeHlawka320Band1BoxCap560370_5,cap_relativeHlawka320Band1BoxCap560371_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560372_0 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580863466914975916721775578872972764673107313363000292698596239203542356219618849388777275995247107426591138513988757622408579911174454779964851141683482560567931657451393219938179418289510708176297270517978999415034245865639335399538855940026624 (-14020629410893901686094261/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_1 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580744953377203794723258905661501601409403338873266313919930025259982013777598547594446208699773492480837941812533766722796904420515771922904460317886945492797494659511687366614238477301727549641181641917270822131844948881425958218262451536883968 (-14020165409181183172355739/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_2 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3582473089133369176357232298575760064001371572060003588558711258107540001615781182142650761177456041279968330411785992724325030513658100611869767858544170827072675258059459761336720348467865401896645104770870817274427555700264230897801475192353026 (-280538634554851666899/67990000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_3 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580564916987516518807821571423318455086444253909822015833030547400967203877530210829701273732297217050295623728679798679768263367833026294424043177889070817614649900000157008233514222890898203735686121591672077028996098219624770696372264630317312 (-7009730123944014797280739/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_4 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580559525272720800190175912973169753691599901700519006219230469865377785726278867972473687407129939948575527242831578436518562245623439511110082208550072858283972283124265741921409776193490497833882354446552583350165706230645786952065751422431488 (-700971971263782103289167/169975000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_5 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3582423026931259710166680272221454785183316881273298144695335842353002515148375342970342131813477653999262161456526878714336271310159939212567428990515442030536746290110864484185819934311577756566905482762798641039363898288533688093383640848888066 (-350668391532232013324583/84987500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_6 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580747584117272940230706884190071732078640459148258679816900596936756671969170895779075299941664590906783680902909318957146424240881400956696963376258711864320320216454033710612604516717230384402119081702731869236339489886811304584503976664330496 (-14020175561767475198094261/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_7 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580479222583281198117581179211597245291787872692010340009878040305006293371928871852933404149808973108340243059627652785331176633864642581795846230427671899050968332250001378887939675882518248240611608023192907935892887004529143437392367142924546 (-14019124584824064950539079/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_8 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3582350981119066782713305548395458603532916843781022784838128570483165546872036380870045414672699481240430064390502246432947592047492745559002050150290902152950365679656025052245751840371819521658923078750923728572225893203542314516990412110000388 (-701322674650397799315833/169975000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_9 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3581019045236099461294645261652981463387196653316040402364660382055825801099536068224917989027228623264168009629561933010713423875074623070556139343785564118786663599614644156474586870482068071457116847782481985774399528559532443194864749932278016 (-7010619352031262734369261/1699750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_10 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580793687185812810265517641695831724694372195752336488285102148229492456799450266372847270659031478909276444516461552463461082593434915724403288952920312086499452253855547434746671049473053432265687694265214426286658382415028459904622852915163394 (-70101780474817419639/16997500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_11 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580925979550283947963611544021072445820717047904585116816622937710505013244483591354266329397947479936136988419999624330394528193901611416956659865814108478241558356660824119670172866328098859994029981479717712958944040011914803975665404847681792 (-14020874339275218547544261/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_12 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3580828173322957911537561066493361306663861111057753200731653103640076433167985273722496222321683803067379781640007379003670170951504495952666389262490272815652557072713625525598330839013505386383745719517004123716756658706843977945452370722910466 (-87628068970912719915573/21246875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_13 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3579767985075061578065099255011256989992179377559875510649036851515676145699664246056835525044809604258858634914140062257389479373943879467470219321457293987820820516545309233605261955881732192839000504782329018000641192094946268080678533450719362 (-5606535924882910552481/1359800000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_14 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3582207123917063917786230500906433823854664040451692459030564052079039956903521817495749054743684827833053763947626194520520747491566594530466730830051079431089198317244061961925900176166066265530678545778293757487878540210542209822266692735168775 (-5610356153154898688879/1359800000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_15 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3582477777581017246642710933370229542690356071724422779137296079834220691860134315435397594346813368549838234176321060473427315117291749104712832058968250323607714630951865962309574950678833131429327236647321383304098227081113883952008026065563908 (-14026950123594955129258239/3399500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560372_16 : ReplayLeaf 126 9 := (decodeReplayLeaf 16 3576629381937822428630309497880538446832503814471933019669553295312347986267938934048820285918703068606377217876589182631270597238549061827697630459334920277318990112842649007661494748998063219400246578508986778279480720712031368287706880443637890 (-5601620433552655236723/1359800000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560372 : ChartTree 126 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560372_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560372_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560372_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560372_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560372_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560372_14)
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560372_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560372_16)))

private def supportIndex_relativeHlawka320Band1BoxCap560372 {n : ℕ} (start : ℕ) (h : start+n≤126)
    (j : Fin n) : Fin 126 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560372_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560372.support (supportIndex_relativeHlawka320Band1BoxCap560372 0 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560372_through126 : ∀ j : Fin 62, ((model_relativeHlawka320Band1BoxCap560372.support (supportIndex_relativeHlawka320Band1BoxCap560372 64 (by decide) j)).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560372 : ∀ j, ((model_relativeHlawka320Band1BoxCap560372.support j).witness).Valid supportGridRelative131d40n128 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560372 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560372_through64 a
    rwa [hEq] at hValid
  by_cases ht126 : j.val<126
  · let a : Fin 62 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560372 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560372_through126 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560372_0_valid : leaf_relativeHlawka320Band1BoxCap560372_0.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560372_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_1_valid : leaf_relativeHlawka320Band1BoxCap560372_1.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560372_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_2_valid : leaf_relativeHlawka320Band1BoxCap560372_2.Valid model_relativeHlawka320Band1BoxCap560372 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560372_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_3_valid : leaf_relativeHlawka320Band1BoxCap560372_3.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560372_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_4_valid : leaf_relativeHlawka320Band1BoxCap560372_4.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560372_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_5_valid : leaf_relativeHlawka320Band1BoxCap560372_5.Valid model_relativeHlawka320Band1BoxCap560372 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560372_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_6_valid : leaf_relativeHlawka320Band1BoxCap560372_6.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560372_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_7_valid : leaf_relativeHlawka320Band1BoxCap560372_7.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560372_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_8_valid : leaf_relativeHlawka320Band1BoxCap560372_8.Valid model_relativeHlawka320Band1BoxCap560372 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560372_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_9_valid : leaf_relativeHlawka320Band1BoxCap560372_9.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560372_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_10_valid : leaf_relativeHlawka320Band1BoxCap560372_10.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560372_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_11_valid : leaf_relativeHlawka320Band1BoxCap560372_11.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560372_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_12_valid : leaf_relativeHlawka320Band1BoxCap560372_12.Valid model_relativeHlawka320Band1BoxCap560372 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560372_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_13_valid : leaf_relativeHlawka320Band1BoxCap560372_13.Valid model_relativeHlawka320Band1BoxCap560372 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560372_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_14_valid : leaf_relativeHlawka320Band1BoxCap560372_14.Valid model_relativeHlawka320Band1BoxCap560372 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560372_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_15_valid : leaf_relativeHlawka320Band1BoxCap560372_15.Valid model_relativeHlawka320Band1BoxCap560372 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560372_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560372_16_valid : leaf_relativeHlawka320Band1BoxCap560372_16.Valid model_relativeHlawka320Band1BoxCap560372 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560372) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560372_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560372 : tree_relativeHlawka320Band1BoxCap560372.Valid model_relativeHlawka320Band1BoxCap560372 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560372_0_valid,leaf_relativeHlawka320Band1BoxCap560372_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560372_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560372_3_valid,leaf_relativeHlawka320Band1BoxCap560372_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560372_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560372_6_valid,leaf_relativeHlawka320Band1BoxCap560372_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560372_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560372_9_valid,leaf_relativeHlawka320Band1BoxCap560372_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560372_11_valid,leaf_relativeHlawka320Band1BoxCap560372_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560372_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560372_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560372_15_valid,leaf_relativeHlawka320Band1BoxCap560372_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560372 (p : ℝ) (hpa : (523/160 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560372.orders model_relativeHlawka320Band1BoxCap560372.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560372,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560372.orders model_relativeHlawka320Band1BoxCap560372.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560372.orders model_relativeHlawka320Band1BoxCap560372.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560372.caps j).Valid (523/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560370_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560371_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560370_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560371_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560372.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560372.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560372,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560372.signs i (model_relativeHlawka320Band1BoxCap560372.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560372 p (523/160 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridRelative131d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative131d40n128,support_relativeHlawka320Band1BoxCap560372,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560372 valid_relativeHlawka320Band1BoxCap560372
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (523/160 : ℝ)≤p) (hb : p≤(131/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (807515101/679900000 : ℝ) (765261117/339950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560370 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560371 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560372 p ha hb X h he ht

#print axioms solution
