-- Prove2me | solution 1 for Hlawka330.b1r67
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:36.487135+00:00
-- url     : https://prove2.me/submissions/6b52679a-50e6-4f9f-aa60-3996b20994b6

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

def gridExponentsRelative271d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111028599918, 10111028599921), (10222418285679, 10222418285682), (10334167440449, 10334167440452),
  (10446274466941, 10446274466944), (10558737787035, 10558737787038), (10671555841398, 10671555841401), (10784727089129, 10784727089132),
  (10898250007401, 10898250007404), (11012123091123, 11012123091126), (11126344852597, 11126344852600), (11240913821199, 11240913821202),
  (11355828543061, 11355828543064), (11471087580757, 11471087580760), (11586689513006, 11586689513009), (11702632934377, 11702632934380),
  (11818916455000, 11818916455003), (11935538700291, 11935538700294), (12052498310677, 12052498310680), (12169793941329, 12169793941332),
  (12287424261904, 12287424261907), (12405387956294, 12405387956297), (12523683722377, 12523683722380), (12642310271773, 12642310271776),
  (12761266329617, 12761266329620), (12880550634320, 12880550634323), (13000161937351, 13000161937354), (13120099003014, 13120099003017),
  (13240360608238, 13240360608241), (13360945542363, 13360945542366), (13481852606939, 13481852606942), (13603080615528, 13603080615531),
  (13724628393501, 13724628393504), (13846494777857, 13846494777860), (13968678617029, 13968678617032), (14091178770706, 14091178770709),
  (14213994109652, 14213994109655), (14337123515531, 14337123515534), (14460565880741, 14460565880744), (14584320108239, 14584320108242),
  (14708385111387, 14708385111390), (14832759813782, 14832759813785), (14957443149108, 14957443149111), (15082434060977, 15082434060980),
  (15207731502783, 15207731502786), (15333334437552, 15333334437555), (15459241837798, 15459241837801), (15585452685385, 15585452685388),
  (15711965971387, 15711965971390), (15838780695952, 15838780695955), (15965895868171, 15965895868174), (16093310505949, 16093310505952),
  (16221023635873, 16221023635876), (16349034293095, 16349034293098), (16477341521202, 16477341521205), (16605944372101, 16605944372104),
  (16734841905901, 16734841905904), (16864033190795, 16864033190798), (16993517302951, 16993517302954), (17123293326398, 17123293326401),
  (17253360352920, 17253360352923), (17383717481947, 17383717481950), (17514363820452, 17514363820455), (17645298482847, 17645298482850),
  (17776520590885, 17776520590888), (17908029273558, 17908029273561), (18039823667003, 18039823667006), (18171902914404, 18171902914407),
  (18304266165900, 18304266165903), (18436912578495, 18436912578498), (18569841315965, 18569841315968), (18703051548771, 18703051548774),
  (18836542453972, 18836542453975), (18970313215141, 18970313215144), (19104363022279, 19104363022282), (19238691071734, 19238691071737),
  (19373296566121, 19373296566124), (19508178714241, 19508178714244), (19643336731003, 19643336731006), (19778769837350, 19778769837353),
  (19914477260181, 19914477260184), (20050458232277, 20050458232280), (20186711992231, 20186711992234), (20323237784373, 20323237784376),
  (20460034858703, 20460034858706), (20597102470817, 20597102470820), (20734439881847, 20734439881850), (20872046358387, 20872046358390),
  (21009921172429, 21009921172432), (21148063601301, 21148063601304), (21286472927602, 21286472927605), (21425148439139, 21425148439142),
  (21564089428864, 21564089428867), (21703295194819, 21703295194822), (21842765040071, 21842765040074), (21982498272654, 21982498272657),
  (22122494205517, 22122494205520), (22262752156459, 22262752156462), (22403271448081, 22403271448084), (22544051407724, 22544051407727),
  (22685091367424, 22685091367427), (22826390663848, 22826390663851), (22967948638251, 22967948638254), (23109764636419, 23109764636422),
  (23251838008620, 23251838008623), (23394168109556, 23394168109559), (23536754298311, 23536754298314), (23679595938302, 23679595938305),
  (23822692397236, 23822692397239), (23966043047057, 23966043047060), (24109647263905, 24109647263908), (24253504428067, 24253504428070),
  (24397613923935, 24397613923938), (24541975139959, 24541975139962), (24686587468604, 24686587468607), (24831450306311, 24831450306314),
  (24976563053448, 24976563053451), (25121925114274, 25121925114277), (25267535896897, 25267535896900), (25413394813231, 25413394813234),
  (25559501278957, 25559501278960), (25705854713487, 25705854713490), (25852454539921, 25852454539924), (25999300185012, 25999300185015),
  (26146391079126, 26146391079129), (26293726656208, 26293726656211), (26441306353741, 26441306353744), (26589129612714, 26589129612717),
  (26737195877585, 26737195877588)
]

def supportGridRelative271d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative271d80n128[i.val]!⟩

theorem supportGridValidRelative271d80n128 : supportGridRelative271d80n128.Valid (271/191:ℚ) (271/191:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1083/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2272894410547/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (97628598049/625000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12272894410547/10000000000000 : ℝ) ^ (1083/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12272894410547/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1083/320:ℚ)) ⟨12272894410547, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13834951979331/10000000000000 : ℝ) ^ (1083/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13834951979331/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1083/320:ℚ)) ⟨13834951979331, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1083/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(557616649/453506250:ℚ),(6539529051/3023375000:ℚ),(720403/1000000:ℚ),(2272894410547/10000000000000:ℚ),(97628598049/625000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0670_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(207531/100000000:ℚ),(207531/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_0_valid : cap_relativeHlawka330Band1Box0670_0.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_0) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978178135907/10000000000000:ℚ),(103701/50000000:ℚ),(1526/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_1_valid : cap_relativeHlawka330Band1Box0670_1.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_1) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(91707154191/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010907/10000000000000:ℚ),(207531/100000000:ℚ),(216081/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_2_valid : cap_relativeHlawka330Band1Box0670_2.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_2) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(91707154191/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978178135907/10000000000000:ℚ),(1526/78125:ℚ),(103701/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_3_valid : cap_relativeHlawka330Band1Box0670_3.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_3) (p:=(1083/320:ℚ)) (caps:=![⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010907/10000000000000:ℚ),(216081/20000000:ℚ),(207531/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_4_valid : cap_relativeHlawka330Band1Box0670_4.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_4) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989089072103/5000000000000:ℚ),(1526/78125:ℚ),(53987/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_5_valid : cap_relativeHlawka330Band1Box0670_5.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_5) (p:=(1083/320:ℚ)) (caps:=![⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(91707154191/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010907/10000000000000:ℚ),(216081/20000000:ℚ),(216081/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_6_valid : cap_relativeHlawka330Band1Box0670_6.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_6) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0670_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989089072103/5000000000000:ℚ),(53987/5000000:ℚ),(1526/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0670_7_valid : cap_relativeHlawka330Band1Box0670_7.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0670_7) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(91707154191/10000000000000:ℚ),(91707154191/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0670 : ChartReplay 128 65 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 156796835965488185833484883795587655665537379512053420947671760241906874087969461496239173393170438300049329446395006016476218542061149690294824530476417773931612079933480472465944020475242958327710634005552731455998715786818531627378708910699026461131153440008582416875962763716853029796282335265429633701985896776168797128923864094732259507295578824454868649764169219885832638124355642938833401606446618778543779667362204980898647245996308117972280589698693793592388707170794483327024032209324283487309060966689217698352335380513047836185587954419379087799413519949397478563581823237654750155445736752188076276759692449582046725933998446616499621302813422945307256744932620017277783669020460709973375631435079147286960015326121408353608495328181346221532022020704976696545978774585807898533218096637856064784239021158381094960644660225194838965642646780808680514118291718973980745192349047065400210685742060887295281216499621712486053047883774553992344534497608658004924478722727191122718211886283254677768521882357515650583648898004825775573823914562284616520166250903835724126956924787265420159348036111499554014864494933764725570574458024378386257906131652123698264634596176985462655990686981336813520255957584393768485542768482714765502581292904719110204193452867527094197704310910373909604443897783230842559103422459464034328387499077696779893167320022500222381068489825593003751470251238254506432161483887773003081896150120979674934171888464428286715329642591885224453501840339094027645676104805257933667891102074293469895052056063314334323455196009944000045389458378179271596109530425369949298917220475567220350587075818983235140336408572280371145558627591365793762259929813 j.val
  caps := ![cap_relativeHlawka330Band1Box0670_0,cap_relativeHlawka330Band1Box0670_1,cap_relativeHlawka330Band1Box0670_2,cap_relativeHlawka330Band1Box0670_3,cap_relativeHlawka330Band1Box0670_4,cap_relativeHlawka330Band1Box0670_5,cap_relativeHlawka330Band1Box0670_6,cap_relativeHlawka330Band1Box0670_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0670_0 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3800432638796217571728058807749352263747626560639508036976910514507779757442405719887317269384488017364377731449425986809499050636443633980388855028360938940194492578316020063601897304051688002542968946262836367879067658005720591200947219617173760 (-52935832649756845254955653/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_1 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3794989403170614192915333056537280820563685760749360841549432072769933125077677445857760346496709239354131346158419329001225858756055621058024360962277550233215636899419072640518691866149297416793676558145026625445395963706918086894690449517072640 (-13215003729336966104721981/3023375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_2 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3800302742749433060858863460775056901408738503904221104414889095664833614689108149206873072366738875537271982604172307871662646648963325001161266666612805200403726397753680607802417060006927750397619639077811326232333801569636654497448234151989504 (-10586804622861181158999039/2418700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_3 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3800535393940505627614916043009087493842950750430296766392448317403710482054148662533823840802953858133153249969779551621318201213570422853488267900082051302773346947406300881770731901981483031935896480673354892151873622279869669909302064445493376 (-13234316232211237335396981/3023375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_4 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3796350537663657369810348625356367244393887122955703071300591372199494475712040528733466830026413356667916340996396081222777771829246142179548355379077494862248710606488645763323798901140756730455530088566284582486511224822162308652345580008132867 (-52878975025352585427771813/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_5 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3800524923074091138229463008706358451035055361516172832116168526364525725681850436854668796369926584833176789165120146042207536599264200095847075225007580377572187607656801251923491693213485597076946281375128978045569985385039789774758066962452740 (-2646855908429929902455553/604675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_6 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3795427694884919122972081200839300292996740325357961932938698332126144193196398784889880610106357298249204574846176181498389378843106732959737485552397528115476738057389009029912474698678473426518321588249127023593242982755754181532962594618233092 (-26433059670032511369173259/6046750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_7 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3800170424338031079218106184208436156336492693307410036686953609310313211275955472581454981881618315081521257071192951999348508121769699031118957735898978946953487467180763648868329651347686059794536462117017411594391555469041811469286581284520066 (-52932180627793172397153789/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_8 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3796592878313202430253854759638305162209947913039164751480437519723105141216231739330563779851855137093564738574761187448188181512984201012267474653741197133959240099760522411662422581222410568166407534596153346054239107858433394808086126967558274 (-52882349250452023516353789/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0670_9 : ReplayLeaf 65 8 := (decodeReplayLeaf 16 3796254164017557051448542973429026566028644372976791629888363759414426972175068761706679521131888499427671901659569334538775671313308445063983785968000368574568067823608795083268423537416845612094937078049518850179463428119393165368257714079449218 (-1057552631026681160793/241870000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0670 : ChartTree 65 8 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0670_0)
              (.leaf leaf_relativeHlawka330Band1Box0670_1))
            (.leaf leaf_relativeHlawka330Band1Box0670_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0670_3)
            (.leaf leaf_relativeHlawka330Band1Box0670_4)))
        (.leaf leaf_relativeHlawka330Band1Box0670_5))
      (.leaf leaf_relativeHlawka330Band1Box0670_6))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band1Box0670_7)
        (.leaf leaf_relativeHlawka330Band1Box0670_8))
      (.leaf leaf_relativeHlawka330Band1Box0670_9))

private def supportIndex_relativeHlawka330Band1Box0670 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0670_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0670.support (supportIndex_relativeHlawka330Band1Box0670 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0670_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band1Box0670.support (supportIndex_relativeHlawka330Band1Box0670 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0670 : ∀ j, ((model_relativeHlawka330Band1Box0670.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0670 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0670_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0670 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0670_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0670_0_valid : leaf_relativeHlawka330Band1Box0670_0.Valid model_relativeHlawka330Band1Box0670 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0670_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_1_valid : leaf_relativeHlawka330Band1Box0670_1.Valid model_relativeHlawka330Band1Box0670 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0670_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_2_valid : leaf_relativeHlawka330Band1Box0670_2.Valid model_relativeHlawka330Band1Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0670_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_3_valid : leaf_relativeHlawka330Band1Box0670_3.Valid model_relativeHlawka330Band1Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0670_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_4_valid : leaf_relativeHlawka330Band1Box0670_4.Valid model_relativeHlawka330Band1Box0670 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0670_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_5_valid : leaf_relativeHlawka330Band1Box0670_5.Valid model_relativeHlawka330Band1Box0670 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0670_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_6_valid : leaf_relativeHlawka330Band1Box0670_6.Valid model_relativeHlawka330Band1Box0670 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0670_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_7_valid : leaf_relativeHlawka330Band1Box0670_7.Valid model_relativeHlawka330Band1Box0670 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0670_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_8_valid : leaf_relativeHlawka330Band1Box0670_8.Valid model_relativeHlawka330Band1Box0670 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0670_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0670_9_valid : leaf_relativeHlawka330Band1Box0670_9.Valid model_relativeHlawka330Band1Box0670 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0670) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0670_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0670 : tree_relativeHlawka330Band1Box0670.Valid model_relativeHlawka330Band1Box0670 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0670_0_valid,leaf_relativeHlawka330Band1Box0670_1_valid⟩,leaf_relativeHlawka330Band1Box0670_2_valid⟩,⟨leaf_relativeHlawka330Band1Box0670_3_valid,leaf_relativeHlawka330Band1Box0670_4_valid⟩⟩,leaf_relativeHlawka330Band1Box0670_5_valid⟩,leaf_relativeHlawka330Band1Box0670_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0670_7_valid,leaf_relativeHlawka330Band1Box0670_8_valid⟩,leaf_relativeHlawka330Band1Box0670_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0670 (p : ℝ) (hpa : (1083/320 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (557616649/453506250 : ℝ) (6539529051/3023375000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0670.orders model_relativeHlawka330Band1Box0670.signs := by
    simpa only [model_relativeHlawka330Band1Box0670,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0670.orders model_relativeHlawka330Band1Box0670.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0670.orders model_relativeHlawka330Band1Box0670.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0670.caps j).Valid (1083/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0670_0_valid
    · exact cap_relativeHlawka330Band1Box0670_1_valid
    · exact cap_relativeHlawka330Band1Box0670_2_valid
    · exact cap_relativeHlawka330Band1Box0670_3_valid
    · exact cap_relativeHlawka330Band1Box0670_4_valid
    · exact cap_relativeHlawka330Band1Box0670_5_valid
    · exact cap_relativeHlawka330Band1Box0670_6_valid
    · exact cap_relativeHlawka330Band1Box0670_7_valid
  have hExtra : model_relativeHlawka330Band1Box0670.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0670.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0670,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0670.signs i (model_relativeHlawka330Band1Box0670.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0670 p (1083/320 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0670,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0670 valid_relativeHlawka330Band1Box0670
private def cap_relativeHlawka330Band1Box0671_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(39759/100000000:ℚ),(207531/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0671_1_valid : cap_relativeHlawka330Band1Box0671_1.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0671_1) (p:=(1083/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(841020213/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(841020213/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0671_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998951429603/5000000000000:ℚ),(187651/50000000:ℚ),(103759/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0671_2_valid : cap_relativeHlawka330Band1Box0671_2.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0671_2) (p:=(1083/320:ℚ)) (caps:=![⟨(841020213/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(841020213/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0671_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997902856803/10000000000000:ℚ),(187651/50000000:ℚ),(39757/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0671_3_valid : cap_relativeHlawka330Band1Box0671_3.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0671_3) (p:=(1083/320:ℚ)) (caps:=![⟨(841020213/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(841020213/10000000000000:ℚ),(841020213/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(841020213/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0671_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995805972343/10000000000000:ℚ),(4691/1250000:ℚ),(4691/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0671_4_valid : cap_relativeHlawka330Band1Box0671_4.Valid (1083/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0671_4) (p:=(1083/320:ℚ)) (caps:=![⟨(841020213/10000000000000:ℚ),(841020213/10000000000000:ℚ)⟩,⟨(841020213/10000000000000:ℚ),(70257843/80000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(841020213/10000000000000:ℚ)⟩,⟨(70257843/80000000000:ℚ),(70257843/80000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0671 : ChartReplay 128 123 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 11451400559216426058822013187770667541855611042825478121919077720771987236678223532145775578798596967861826845308931338524777628498312456757530810746797344066502137549206606618073804691277168059018876114040351284236237729735859153103735254694337812066847512398392728282889920614411262504304723098025077956652724912450525867982863540928244515977922189676382300186241010728367941663275537516344887655814496605567678424137161206159787917300183326402642774403647848392557775910776748547264445173910717734629201437571367199422236003588243873981393471651088534594123448944531357123082220525488301413602560245351560592348683104021693869294672857200307547358564858364381021504314756866788437100138778664092494564710158221767523016077577132791078271128365431200361928420075365681476148511380101004815988490660006447389193960244392880318159114509781179220388073645753478631456077381123539313856250038478653384853208330415598053124683997918983440986133896682120282602341469480815231436249782318923596824329198570855255215455239934868468502502141474070926216672022294308486357474366041818607397881223830750833041225139378367929573120573583125454904133238337732872445192960085019844604090835859267540058159487856287955922779753458197703456398806350399083503215260884660152468538303040656996912267291276811367333388869487094734444027711963201953513942827264631699484623903436839456602421600084971163768059359409985922252780592339343145111755326077579919808258147654618778375550432175300413260909390213309305716029786769916141202817606113967137428045101870703449164457207445393260200387271537534733727289403258185319073083849184153724060515144097076688261663061865134941589050206886365242390223430697697052860429250543680771600874336819498636638888008537953515875430899372473726750074890188148029766762628969530462215937810459426985973652167295828104839190029678363393680885356434522853854879505930533727139192719368795721587011292625827538324100243963719438259993951586535538378927676701470906191562435745307123443643731755848758697593990287248211976052169833773921734472720850918034822382836324729930809875384918290843454102491044431740833902116210515379498644820826392577699087180989096957105896878566081999435201155825230122383762952241573253661118653404820910009447065283544017491202989845601006383107561471975057160958539310918711857306482712766930667739665113064945512320436170479082068766041661019838224007843913774316112804813818123007282540018780287903856642659546297026530080039118226708444591906454611029131078478864802457338800314513544122568640476718906816201395974530547693292044380232890609917407499976654685736094928264892235676383114260154964344911625103789743854644557969730396295981793975500487008506353467083684412932987525609161980661592570479438127630094489962229914069015741174010183415029741940772350012264339773428266505600874572588914636063355238630526902973735315497150658488185643562873330166709453600766732709469918791498689823669246360551268131352717944172696703219709619964167596962597465226000351670627840003351490004463451688569542973314594639231071699665353987975309661492262370256353777769939216498300271224718590193361868083915245315252602415888894628007789237622 j.val
  caps := ![cap_relativeHlawka330Band1Box0670_0,cap_relativeHlawka330Band1Box0671_1,cap_relativeHlawka330Band1Box0671_2,cap_relativeHlawka330Band1Box0671_3,cap_relativeHlawka330Band1Box0671_4,cap_relativeHlawka330Band1Box0670_3,cap_relativeHlawka330Band1Box0670_1,cap_relativeHlawka330Band1Box0670_4,cap_relativeHlawka330Band1Box0670_5,cap_relativeHlawka330Band1Box0670_6,cap_relativeHlawka330Band1Box0670_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0671_0 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800387785980383484690460815110608642893433475207368236251564793602787352114270731565579167236596215058125421508383793243210864719877136067686730392702827804076852613642178218152403047655559563713179398330750169379338252847906724653321319863963904 (-52935207925318224138316959/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_1 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3799852000601928971021069728802051739026317577415151015223133874998886146148373385312444369454768460639859551182952773662942828037672468053981754782405100365046196453154928355118924904501948884978785797250673261637305144877819298752630217099858176 (-13231936352353787121642447/3023375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_2 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800495568182427370582417413830116141738812968523050462077052356011107278066929611858217618787650771194639917897129391937238263084091588647736515482976417897120106389297373783269677208500583080284397898784927038159628509949965412285910703030947969 (-13234177357505303871591741/3023375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_3 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800425554030882451889654105626896171297960578115705670085546303856742404914831543218290717938604592599100666692231713472956476643178908246752131038049917126506317916839854411742066337215996872637959589259128303952421667997497230556799230398234755 (-10587146812583577708788079/2418700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_4 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800478377207717876220475568873075534709701653141795159972609643703732949855183883867331841257501551856245919048143837533068760793568325250811045279301359816461567519377771468774794855394160319593339547122711464457089320680119256695125216071667972 (-2646823508200987758842619/604675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_5 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800486920601210475437625081356195601396160960909070483699225487430778688844627269886332011716519315190205514626190846555501511678849894937351463398746306481905216338866326673056043189215693114485820151139134945443451002549601900425016444339507460 (-13234147196286256028775369/3023375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_6 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800585456142614966501207724942701787384711363666146301774725285373705210983475655824132729846014490435852301362895469588986284615547465094584503259541724447798846196785807304216121394850206814383262857357093289090265156175749072376362706262708480 (-52937960692665709671893577/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_7 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800534195781662191750622975164840339165565931975000587629856744850357805662245896453603198565633934443895573220231693854692643090901132793584917254042616392903799536629356407224365096817218182530559521150574407757918628862519238595270890399617280 (-26468623991652912352586691/6046750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_8 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800334806521960024814874636782499200498546773947011394692173007411045771232111336428356952933352964314789080343626871338385382930779105152580395709830532434405233029548301495663690654283678510915550910118795958155961122577462430348626771643879680 (-10586894327602896122124039/2418700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_9 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800577199265367461475319272750934353319872466889974547883007927033796480414176224438926642770860949172026319295475293369709847599245487699966930891329271889489141897338163864934494749084299056810859741894723821510591972256445643847474354457649282 (-52937846778065697226596813/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_10 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800515025240167182756710659688612802776717770235993916948134986947590763926579858477487813084074820587432612722144228126580374343465732855780857067949695138801815206761239756527885107165939377425333626515877222600608057068733647012129344298479744 (-1654280646755662730058057/377921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_11 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800153832442742812519245168675192460701409399611897587055617693006278883832287455112023104878390547270402894036682258039249951183123520536742348861913452217259104353827211434035460026302132496321103214535756817614525070975561595080339904614834304 (-52931949513045018162205653/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_12 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3799908444302226661994731904285363153839639184824865132435110487749145100631065454994343508004173216473338727787364613560586922331035319674394667733098049163992495654841523054891248626035381969437274936390665828582376845590943115812989566741291136 (-26464265946234575446342221/6046750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_13 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3799921311486327479235809075830529402415382406063877632601370903787310961185918063189211331490821623806060917567826835739684535078362726545319584014084361746498923645892294970341042260932923017321899480733712619855212162972580601169741598607392896 (-52928710588226899742132271/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_14 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3800263672352365420146040151981797411585319314115252754819097477145343078658050352690914734999009198261003069648608218764671789582108005407083773567662118199246057060195969389749394730277709988755586307539239404106431398161205830936550950345527561 (-52933480112651687359053789/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_15 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3799980411973624759150686752132764021434458086148168145076729853194452247841753311357603298143354560112749931782984263660928255140166970520201574905519690675438709384111585784357060418099189698248927169928658319442477892758549068116263347515445511 (-52929534515033701718103789/12093500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0671_16 : ReplayLeaf 123 11 := (decodeReplayLeaf 16 3795612002971353236314846792212449496446434202836357499832857169380918621557955993369902345166696441030748347720900650428481119975789662076525498097793700722014532134194671805632493819713882855600840510070143069200409886841502078612212442561024130 (-13217171502461858842223259/3023375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0671 : ChartTree 123 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0671_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0671_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0671_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0671_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band1Box0671_4)
                        (.leaf leaf_relativeHlawka330Band1Box0671_5))))))
              (.leaf leaf_relativeHlawka330Band1Box0671_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0671_7)
              (.leaf leaf_relativeHlawka330Band1Box0671_8)))
          (.leaf leaf_relativeHlawka330Band1Box0671_9))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0671_10)
            (.leaf leaf_relativeHlawka330Band1Box0671_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0671_12)
            (.leaf leaf_relativeHlawka330Band1Box0671_13))))
      (.leaf leaf_relativeHlawka330Band1Box0671_14))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0671_15)
      (.leaf leaf_relativeHlawka330Band1Box0671_16))

private def supportIndex_relativeHlawka330Band1Box0671 {n : ℕ} (start : ℕ) (h : start+n≤123)
    (j : Fin n) : Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0671_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0671.support (supportIndex_relativeHlawka330Band1Box0671 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0671_through123 : ∀ j : Fin 59, ((model_relativeHlawka330Band1Box0671.support (supportIndex_relativeHlawka330Band1Box0671 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0671 : ∀ j, ((model_relativeHlawka330Band1Box0671.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0671 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0671_through64 a
    rwa [hEq] at hValid
  by_cases ht123 : j.val<123
  · let a : Fin 59 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0671 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0671_through123 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0671_0_valid : leaf_relativeHlawka330Band1Box0671_0.Valid model_relativeHlawka330Band1Box0671 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0671_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_1_valid : leaf_relativeHlawka330Band1Box0671_1.Valid model_relativeHlawka330Band1Box0671 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0671_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_2_valid : leaf_relativeHlawka330Band1Box0671_2.Valid model_relativeHlawka330Band1Box0671 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0671_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_3_valid : leaf_relativeHlawka330Band1Box0671_3.Valid model_relativeHlawka330Band1Box0671 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0671_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_4_valid : leaf_relativeHlawka330Band1Box0671_4.Valid model_relativeHlawka330Band1Box0671 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band1Box0671_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_5_valid : leaf_relativeHlawka330Band1Box0671_5.Valid model_relativeHlawka330Band1Box0671 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0671_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_6_valid : leaf_relativeHlawka330Band1Box0671_6.Valid model_relativeHlawka330Band1Box0671 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0671_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_7_valid : leaf_relativeHlawka330Band1Box0671_7.Valid model_relativeHlawka330Band1Box0671 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0671_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_8_valid : leaf_relativeHlawka330Band1Box0671_8.Valid model_relativeHlawka330Band1Box0671 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0671_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_9_valid : leaf_relativeHlawka330Band1Box0671_9.Valid model_relativeHlawka330Band1Box0671 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0671_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_10_valid : leaf_relativeHlawka330Band1Box0671_10.Valid model_relativeHlawka330Band1Box0671 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0671_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_11_valid : leaf_relativeHlawka330Band1Box0671_11.Valid model_relativeHlawka330Band1Box0671 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0671_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_12_valid : leaf_relativeHlawka330Band1Box0671_12.Valid model_relativeHlawka330Band1Box0671 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0671_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_13_valid : leaf_relativeHlawka330Band1Box0671_13.Valid model_relativeHlawka330Band1Box0671 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0671_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_14_valid : leaf_relativeHlawka330Band1Box0671_14.Valid model_relativeHlawka330Band1Box0671 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0671_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_15_valid : leaf_relativeHlawka330Band1Box0671_15.Valid model_relativeHlawka330Band1Box0671 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0671_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0671_16_valid : leaf_relativeHlawka330Band1Box0671_16.Valid model_relativeHlawka330Band1Box0671 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0671) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0671_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0671 : tree_relativeHlawka330Band1Box0671.Valid model_relativeHlawka330Band1Box0671 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0671_0_valid,⟨leaf_relativeHlawka330Band1Box0671_1_valid,⟨leaf_relativeHlawka330Band1Box0671_2_valid,⟨leaf_relativeHlawka330Band1Box0671_3_valid,⟨leaf_relativeHlawka330Band1Box0671_4_valid,leaf_relativeHlawka330Band1Box0671_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0671_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0671_7_valid,leaf_relativeHlawka330Band1Box0671_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0671_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0671_10_valid,leaf_relativeHlawka330Band1Box0671_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0671_12_valid,leaf_relativeHlawka330Band1Box0671_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0671_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0671_15_valid,leaf_relativeHlawka330Band1Box0671_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0671 (p : ℝ) (hpa : (1083/320 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (557616649/453506250 : ℝ) (6539529051/3023375000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0671.orders model_relativeHlawka330Band1Box0671.signs := by
    simpa only [model_relativeHlawka330Band1Box0671,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0671.orders model_relativeHlawka330Band1Box0671.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0671.orders model_relativeHlawka330Band1Box0671.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0671.caps j).Valid (1083/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0670_0_valid
    · exact cap_relativeHlawka330Band1Box0671_1_valid
    · exact cap_relativeHlawka330Band1Box0671_2_valid
    · exact cap_relativeHlawka330Band1Box0671_3_valid
    · exact cap_relativeHlawka330Band1Box0671_4_valid
    · exact cap_relativeHlawka330Band1Box0670_3_valid
    · exact cap_relativeHlawka330Band1Box0670_1_valid
    · exact cap_relativeHlawka330Band1Box0670_4_valid
    · exact cap_relativeHlawka330Band1Box0670_5_valid
    · exact cap_relativeHlawka330Band1Box0670_6_valid
    · exact cap_relativeHlawka330Band1Box0670_7_valid
  have hExtra : model_relativeHlawka330Band1Box0671.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0671.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0671,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0671.signs i (model_relativeHlawka330Band1Box0671.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0671 p (1083/320 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0671,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0671 valid_relativeHlawka330Band1Box0671
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1083/320 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (557616649/453506250 : ℝ) (6539529051/3023375000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0670 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0671 p ha hb X h he ht

#print axioms solution
