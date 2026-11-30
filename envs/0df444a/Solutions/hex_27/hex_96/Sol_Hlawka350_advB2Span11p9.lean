-- Prove2me | solution 1 for Hlawka350.advB2Span11p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:51.053605+00:00
-- url     : https://prove2.me/submissions/590906e0-8b48-4817-9b0b-f9fe3aaca3cb

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_0_valid : cap_adv350B2Span11_10_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_1_valid : cap_adv350B2Span11_10_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_2_valid : cap_adv350B2Span11_10_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_3_valid : cap_adv350B2Span11_10_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_3) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_4_valid : cap_adv350B2Span11_10_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_5_valid : cap_adv350B2Span11_10_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_6_valid : cap_adv350B2Span11_10_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_7_valid : cap_adv350B2Span11_10_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_8_valid : cap_adv350B2Span11_10_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_9_valid : cap_adv350B2Span11_10_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_9) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_10_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_10_10_valid : cap_adv350B2Span11_10_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_10_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_10 : ChartReplay 64 63 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 55176912285507867084317787994103193349529356807610264557452087723410267866954681133385783990856522796781968299251019470354970047533602333055866577269460784447990892671949594571078327762497055604943620107054662420046393457898711280791837582770276212813267125752725069609587681005357913390607204143602692511795400968935504653596028532725337241695224493478107390622049164480653507813224988658962630844128849195683700479969116729421225025150400818253715928290725022201389018326587602437298013664604642367634459238899765029772713409909815607116592282854148677049992477779363402072807296104042556201279819721135135861829284235103679948898490593306099845478315518377608896301840123994257422013655996739058314519448290166314677459283560006468502873876638713797883209522503621717528294242943697701795709195187482660486016880830209393113877134272974179457866477647417746321202900384765118613206547641211058234434378075567568091147371212557909944430059802814197715609727418944690750566928762109275316903426489161250521307128182152563883678980257140857435151977890195064878480716073612178786491002965557346786896005152392114809370844972961703685659770840458725305370969989235095655652965810388969266999954837937411582561045148192046760331698073815717574798206069506754216711551564250386712200438552150598031823502903235134591204039437443243348471834247109720726959941474972781434314539452448122470235600887101063889104239510633018475358388676609874710312671920766855156026348173554633442993088832881121837934412999084409249105408737159141276996970009449517236529606440763850897895484463110866653930735623847930126826679050429536416772014339489 j.val
  caps := ![cap_adv350B2Span11_10_0,cap_adv350B2Span11_10_1,cap_adv350B2Span11_10_2,cap_adv350B2Span11_10_3,cap_adv350B2Span11_10_4,cap_adv350B2Span11_10_5,cap_adv350B2Span11_10_6,cap_adv350B2Span11_10_7,cap_adv350B2Span11_10_8,cap_adv350B2Span11_10_9,cap_adv350B2Span11_10_10]
  extra := asRow 0 0

private def leaf_adv350B2Span11_10_0 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4225600763007738297918608645334839130055228968252976578467250440108518111413129028487559567763354757071028789322317314311240573038945523262700903487117556188408694118637603438755834193536313082621632572410654449936059816371219838753572288951353600 (-1216727063673719631/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_1 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4215929120636023214251085110908321848303591146959476251634756586182917412588751360948039129984102191423976989776970998933224114152412200272686835275373246376984035814509923884852188017258477882797703749547624896544003556523887933000776174670135424 (-1213942218584525979/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_2 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4080667718550976956173047959751912420646767967232008286994948060220063822358340509381938292943788415553843628136720798416730596942463966463410869389793911276170000637618053816104476942897643310303332529775368144837485643936863084177558157093896449 (-146874349474099011/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_3 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4177390107015418971465154718252565319682633366344107165051960906122936188330561190965302876442149634755725253452371636289979284164671042397792090408989550312338311279848804525268041197811554970491780203913433906743200800076180839316689222367703170 (-6014225968055751/1250000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_4 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3947288910525169587896703180767809409584088804101576363500767639980142609291444106141009949801167169186780117466028535367032847198898724558153919736593239510144156134089812000567196679533312249060136944298507048848444906864477071326320845801357442 (-568294731493112607/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_5 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4065019946384586364933901821932844926556894063569093303967782506005758634341192103616843163411640274493362674254075867742247216297160632146724115401009986314575917121572091810655900206987503624605764845949562558718109205765876041533527691147788418 (-292622289613067001/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_6 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4200873343126001630913237157411203771580032818088846043753171523597675848884699780167412092748951712084598946615820634453481413779298150935155740716479161516395200546921527738186312180155115476031279597633716335460378807327199058533581152557768834 (-1209607014133511769/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_7 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4160085411403251900876613538530857072024770396583966744818310239565021933583491818328957967786832350193175110031973848836972065646513241085880567480327440024129891009170757691833833293110689383243038670741176917340436041153483842881343172246372610 (-598931229911648037/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_8 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4021518940242527079310937511885332567915581368033452817876185099390396577400748713181507238174331137271318168385980736169793156457328951086703494847152339065605631238099451431623274151196348718246430351641652518557989123506078933927428100249743490 (-1209858041174562861/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_9 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4134618805655926991978567042100805816396725086003605774115002197770841469174363763317728014612951239992522924920341862670341859485985495508245068181621704468414594415957403222606103846176529359508460370426014374898664452416087618221029811572564232 (-595264785131249850681/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_10_10 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 4222226695610838928420260470112691140945798548373662665650054775605825924270723709420812377936978472338314247562382898083975716249224331054934723653936332357386056451924875580559072573470074431120474483754969157128893410853398657710706277254664322 (-60787776634202919/12500000000000000:ℚ) true)

private def tree_adv350B2Span11_10 : ChartTree 63 11 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.leaf leaf_adv350B2Span11_10_0)
                    (.leaf leaf_adv350B2Span11_10_1))
                  (.leaf leaf_adv350B2Span11_10_2))
                (.leaf leaf_adv350B2Span11_10_3))
              (.leaf leaf_adv350B2Span11_10_4))
            (.leaf leaf_adv350B2Span11_10_5))
          (.leaf leaf_adv350B2Span11_10_6))
        (.split 0 false
          (.leaf leaf_adv350B2Span11_10_7)
          (.leaf leaf_adv350B2Span11_10_8)))
      (.leaf leaf_adv350B2Span11_10_9))
    (.leaf leaf_adv350B2Span11_10_10)

private theorem support_adv350B2Span11_10 : ∀ j, ((model_adv350B2Span11_10.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_10_0_valid : leaf_adv350B2Span11_10_0.Valid model_adv350B2Span11_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B2Span11_10_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_1_valid : leaf_adv350B2Span11_10_1.Valid model_adv350B2Span11_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_10_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_2_valid : leaf_adv350B2Span11_10_2.Valid model_adv350B2Span11_10 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_10_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_3_valid : leaf_adv350B2Span11_10_3.Valid model_adv350B2Span11_10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B2Span11_10_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_4_valid : leaf_adv350B2Span11_10_4.Valid model_adv350B2Span11_10 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B2Span11_10_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_5_valid : leaf_adv350B2Span11_10_5.Valid model_adv350B2Span11_10 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_10_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_6_valid : leaf_adv350B2Span11_10_6.Valid model_adv350B2Span11_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_10_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_7_valid : leaf_adv350B2Span11_10_7.Valid model_adv350B2Span11_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B2Span11_10_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_8_valid : leaf_adv350B2Span11_10_8.Valid model_adv350B2Span11_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B2Span11_10_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_9_valid : leaf_adv350B2Span11_10_9.Valid model_adv350B2Span11_10 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_10_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_10_10_valid : leaf_adv350B2Span11_10_10.Valid model_adv350B2Span11_10 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_10) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B2Span11_10_10 (by decide +kernel)

private theorem valid_adv350B2Span11_10 : tree_adv350B2Span11_10.Valid model_adv350B2Span11_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_10_0_valid,leaf_adv350B2Span11_10_1_valid⟩,leaf_adv350B2Span11_10_2_valid⟩,leaf_adv350B2Span11_10_3_valid⟩,leaf_adv350B2Span11_10_4_valid⟩,leaf_adv350B2Span11_10_5_valid⟩,leaf_adv350B2Span11_10_6_valid⟩,⟨leaf_adv350B2Span11_10_7_valid,leaf_adv350B2Span11_10_8_valid⟩⟩,leaf_adv350B2Span11_10_9_valid⟩,leaf_adv350B2Span11_10_10_valid⟩

theorem middlePrimal_replay_adv350B2Span11_10 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_10.orders model_adv350B2Span11_10.signs := by
    simpa only [model_adv350B2Span11_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_10.orders model_adv350B2Span11_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_10.orders model_adv350B2Span11_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_10.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_10_0_valid
    · exact cap_adv350B2Span11_10_1_valid
    · exact cap_adv350B2Span11_10_2_valid
    · exact cap_adv350B2Span11_10_3_valid
    · exact cap_adv350B2Span11_10_4_valid
    · exact cap_adv350B2Span11_10_5_valid
    · exact cap_adv350B2Span11_10_6_valid
    · exact cap_adv350B2Span11_10_7_valid
    · exact cap_adv350B2Span11_10_8_valid
    · exact cap_adv350B2Span11_10_9_valid
    · exact cap_adv350B2Span11_10_10_valid
  have hExtra : model_adv350B2Span11_10.extra.eval (chartPoint p X)≤model_adv350B2Span11_10.extra.bound := by
    simp only [model_adv350B2Span11_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_10.signs i (model_adv350B2Span11_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_10 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_10 valid_adv350B2Span11_10
private def cap_adv350B2Span11_11_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_11_2_valid : cap_adv350B2Span11_11_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_11_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_11 : ChartReplay 64 56 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 3090851599429175141304488115492523130493349488027147871263720118376283284891867231847888643056291802161517502648363062357959165936600854029409950679939108948565666219936619209660247108126819217315257797505111398027288066416017785381935229616828516420727516002614237475034232887137758402524055772678767268185996556969271638857100466095351827334117367984944318788841958696096412265861042418662213817255338684683637935569015071815284327243041757799147356580198381252879398274426294526337928150685086822457805239159397906055553186739978956366343244641211317976523437575909995168739719146768360544866864706491906487468360603477430118367388090423611261342740703862721163939846547635668950850752180142727313812214136780541240736446742767849481777809720451320565146603248113578047743029056457269341181078899299407723358831246886227513234454227107932463608786159633138403278819479357017650013437701692142831127249803797566603411859969170861133546405225415345038615952285416690236780754667171077095378816146067163962493135250104798135495687180124060101248538028969011428628476069064690132308286692045304604619607260354521673321602355684806100854366547750054737929510793045486376806759703700331204848590046234789852618002013023084766250586740437866840111347322495150852293617312692712130244059638487747241957231594891079780958101901961461735345086464817884215346362375557015260693404506402089665135939561615675542659599836701114215755175579934761858521284066491 j.val
  caps := ![cap_adv350B2Span11_10_0,cap_adv350B2Span11_10_1,cap_adv350B2Span11_11_2,cap_adv350B2Span11_10_3,cap_adv350B2Span11_10_4,cap_adv350B2Span11_10_2,cap_adv350B2Span11_10_6,cap_adv350B2Span11_10_7,cap_adv350B2Span11_10_8,cap_adv350B2Span11_10_9]
  extra := asRow 0 0

private def leaf_adv350B2Span11_11_0 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4225495272935655860765000264752043360555555964643609003068907009477559947845231674256902393637567684898133528165504297183823198514684596120404614412900855328183603675768653323845688603540586683143213654209918838120968805449495434189303135508234496 (-1216696680575449281/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_1 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4216504992241868476855534496529093857092299978665675966733714194107430493733297999483044775382338333677811928913718795218014534514389887338347332174807517741504096090974381186694746721986886576087650949904362993271920480734728910274560914426015872 (-607054008398575753353/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_2 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4099549712139696595082638241945228811197749463620216667816474784119343060039060801827746941270068847366581123693444842628568298027028069522790869475434060858356426817507370411016866911766725290963865520642895322038976054653006433978209996378079489 (-590215844716102191/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_3 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4182447118742542590963733658367469906547521599814105682491341841300178646086781853045336436990556768152887432438327425423470647152014907445514814045405245094581600971542062306170354581120082502013690100655644038936427515230413332185731949401018498 (-301075331200428752841/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_4 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3816121747442705226009191977383774282187210668989500838251946823418891259309176695470136427619537632467598527644053191053811741225546222466559323330818982442008707912052235148258598031905313941088236766953719700274802630602411001565662023111278853 (-137352617081482863/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_5 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4152673965454969113934345084026407485669156363195569137997108308781642654927596503474222221645138328359397682906470629173786016248390170182478074383086655944735810333305888593305790254792651086727429160674022579607742880538035327558015720779284741 (-149466047324375499/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_6 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4207959384760573946625186688896888415228571217978166497059825269045727004356072192260818838219037097961329294392102907037192921870776748396100517758575229758146949695009587310869892513037344788514339058434970178768441549446413020786793554054975618 (-1211647361416600617/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_7 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3913132475437506675046544650893062959797074592623148151028501607052517678144700176022263175887120838835823724753556215716835499899246046966905430478079785754915009106727245806010185067696833075642428050356791015481564314113672204030228888786174215 (-1204854307439277567/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_8 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4129939891184692934684312932599891222733740967599357746641790510530834885238050508926277960285396357329215560884082413992654872851207723291200069800108196598380239713837440369620282230409750493523960082568959984473047334019886736103117902844563720 (-1189182302754721201863/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_11_9 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 4216204514841486869521768469932852281007305269450538477207686585093703852672707636479738833653176667564206840870289827652104882792580620484125705449909063428312918387239149167226229373126142021706606576203975599646031069854839872468093944090755202 (-1214021480559208791/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_11 : ChartTree 56 10 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.split 1 true
                (.split 0 false
                  (.leaf leaf_adv350B2Span11_11_0)
                  (.leaf leaf_adv350B2Span11_11_1))
                (.leaf leaf_adv350B2Span11_11_2))
              (.leaf leaf_adv350B2Span11_11_3))
            (.leaf leaf_adv350B2Span11_11_4))
          (.leaf leaf_adv350B2Span11_11_5))
        (.split 1 false
          (.leaf leaf_adv350B2Span11_11_6)
          (.leaf leaf_adv350B2Span11_11_7)))
      (.leaf leaf_adv350B2Span11_11_8))
    (.leaf leaf_adv350B2Span11_11_9)

private theorem support_adv350B2Span11_11 : ∀ j, ((model_adv350B2Span11_11.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_11_0_valid : leaf_adv350B2Span11_11_0.Valid model_adv350B2Span11_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B2Span11_11_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_1_valid : leaf_adv350B2Span11_11_1.Valid model_adv350B2Span11_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_11_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_2_valid : leaf_adv350B2Span11_11_2.Valid model_adv350B2Span11_11 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_11_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_3_valid : leaf_adv350B2Span11_11_3.Valid model_adv350B2Span11_11 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B2Span11_11_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_4_valid : leaf_adv350B2Span11_11_4.Valid model_adv350B2Span11_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_11_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_5_valid : leaf_adv350B2Span11_11_5.Valid model_adv350B2Span11_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_11_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_6_valid : leaf_adv350B2Span11_11_6.Valid model_adv350B2Span11_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B2Span11_11_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_7_valid : leaf_adv350B2Span11_11_7.Valid model_adv350B2Span11_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B2Span11_11_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_8_valid : leaf_adv350B2Span11_11_8.Valid model_adv350B2Span11_11 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_11_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_11_9_valid : leaf_adv350B2Span11_11_9.Valid model_adv350B2Span11_11 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_11) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B2Span11_11_9 (by decide +kernel)

private theorem valid_adv350B2Span11_11 : tree_adv350B2Span11_11.Valid model_adv350B2Span11_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_11_0_valid,leaf_adv350B2Span11_11_1_valid⟩,leaf_adv350B2Span11_11_2_valid⟩,leaf_adv350B2Span11_11_3_valid⟩,leaf_adv350B2Span11_11_4_valid⟩,leaf_adv350B2Span11_11_5_valid⟩,⟨leaf_adv350B2Span11_11_6_valid,leaf_adv350B2Span11_11_7_valid⟩⟩,leaf_adv350B2Span11_11_8_valid⟩,leaf_adv350B2Span11_11_9_valid⟩

theorem middlePrimal_replay_adv350B2Span11_11 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_11.orders model_adv350B2Span11_11.signs := by
    simpa only [model_adv350B2Span11_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_11.orders model_adv350B2Span11_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_11.orders model_adv350B2Span11_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_11.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_10_0_valid
    · exact cap_adv350B2Span11_10_1_valid
    · exact cap_adv350B2Span11_11_2_valid
    · exact cap_adv350B2Span11_10_3_valid
    · exact cap_adv350B2Span11_10_4_valid
    · exact cap_adv350B2Span11_10_2_valid
    · exact cap_adv350B2Span11_10_6_valid
    · exact cap_adv350B2Span11_10_7_valid
    · exact cap_adv350B2Span11_10_8_valid
    · exact cap_adv350B2Span11_10_9_valid
  have hExtra : model_adv350B2Span11_11.extra.eval (chartPoint p X)≤model_adv350B2Span11_11.extra.bound := by
    simp only [model_adv350B2Span11_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_11.signs i (model_adv350B2Span11_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_11 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_11 valid_adv350B2Span11_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_10 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_11 p ha hb X h

#print axioms solution
