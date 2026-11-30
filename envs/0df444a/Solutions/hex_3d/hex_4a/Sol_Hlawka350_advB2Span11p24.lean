-- Prove2me | solution 1 for Hlawka350.advB2Span11p24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:40:59.424124+00:00
-- url     : https://prove2.me/submissions/f71a1fd6-f41d-492f-baa5-249adf440c14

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
private def cap_adv350B2Span11_73_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_0_valid : cap_adv350B2Span11_73_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_1_valid : cap_adv350B2Span11_73_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_2_valid : cap_adv350B2Span11_73_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_3_valid : cap_adv350B2Span11_73_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_3) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_4_valid : cap_adv350B2Span11_73_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_5_valid : cap_adv350B2Span11_73_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_73_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_73_6_valid : cap_adv350B2Span11_73_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_73_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_73 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 76305826171144098023221086936645698675010770314924500108192784346802610646038751422295527135013088630049020873683945327738372426546242400265243920131680223709527780723887174516448684987145504510375504492905399203454384080319751913531956604893265184392818331125548895245229226600550232351708811180356152162273412012189586173146712537294796913733107139528056866375121750588446750112840526438728580087538554233150696151162362489953140751139411362256221477312903075678040229427515871868253622878672970081684148402367634578264802423364186416068567336957804804903887159964755704117487518211275293216255761492046054470600578549789742031650061580603399854822593787447573830299198277160625016784622565536349920141754458308947586706552285593448795451537361278942917213224784609403206958 j.val
  caps := ![cap_adv350B2Span11_73_0,cap_adv350B2Span11_73_1,cap_adv350B2Span11_73_2,cap_adv350B2Span11_73_3,cap_adv350B2Span11_73_4,cap_adv350B2Span11_73_5,cap_adv350B2Span11_73_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_73_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4224502233676852791962576599948249963993121922423137328389274508677680339296634428800915641069626155420355906560190749744167055105680211645600409554399233716619515864596785768647397961487724412537774016667914762240250871559252009811690848088097024 (-1216410765973091361/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_73_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3850116639461958321195233914051762586541065976411780188006765750293838052632201795892323770393786779812569131396452327354404794702517422225379998792858055478427390937311467282496107171132637228336487888385957066754322374502827952935724194599862402 (-110860948660157043/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_73_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4008742894354472312814193938678472687947298878868241172012730025147126580152312959078757206412125638548022127850047219216455264103360096509233166092138130678166533712690448781144504698304812497366678796648791702182912471076176601882554831492538625 (-288571152778152971871/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_73_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3953263607738617982323195568819531434240114355013401592275485181672023920538398284146042060077655641077290874100919047701605951677290403883431154455875638698457245946668427628782602008398962439996370961292493590634542196745871341687309493532840064 (-569154907213964937/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_73_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4201235499659887854193676371215032320764221708942538275725770438942474107705703769650570924390943440911889179619310838345578920529213471326694881298503222108970606306593386062462615616174259342998000660991941731012657242983368763591218723385262218 (-1209711305453450607/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_73_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 4154695441752318364597234744858745355101824302421412788146783343751553077367115319289630802909922224814904178773521784598481000378277623652838554543116696469408489757696875828152472896957268851645484649424664066667313111648231632727083355903631492 (-299077615589697789/62500000000000000:ℚ) true)

private def tree_adv350B2Span11_73 : ChartTree 30 7 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350B2Span11_73_0)
            (.leaf leaf_adv350B2Span11_73_1))
          (.leaf leaf_adv350B2Span11_73_2))
        (.leaf leaf_adv350B2Span11_73_3))
      (.leaf leaf_adv350B2Span11_73_4))
    (.leaf leaf_adv350B2Span11_73_5)

private theorem support_adv350B2Span11_73 : ∀ j, ((model_adv350B2Span11_73.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_73_0_valid : leaf_adv350B2Span11_73_0.Valid model_adv350B2Span11_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B2Span11_73_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_73_1_valid : leaf_adv350B2Span11_73_1.Valid model_adv350B2Span11_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_73_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_73_2_valid : leaf_adv350B2Span11_73_2.Valid model_adv350B2Span11_73 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B2Span11_73_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_73_3_valid : leaf_adv350B2Span11_73_3.Valid model_adv350B2Span11_73 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_73_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_73_4_valid : leaf_adv350B2Span11_73_4.Valid model_adv350B2Span11_73 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_73_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_73_5_valid : leaf_adv350B2Span11_73_5.Valid model_adv350B2Span11_73 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_73) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_73_5 (by decide +kernel)

private theorem valid_adv350B2Span11_73 : tree_adv350B2Span11_73.Valid model_adv350B2Span11_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B2Span11_73_0_valid,leaf_adv350B2Span11_73_1_valid⟩,leaf_adv350B2Span11_73_2_valid⟩,leaf_adv350B2Span11_73_3_valid⟩,leaf_adv350B2Span11_73_4_valid⟩,leaf_adv350B2Span11_73_5_valid⟩

theorem middlePrimal_replay_adv350B2Span11_73 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_73.orders model_adv350B2Span11_73.signs := by
    simpa only [model_adv350B2Span11_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_73.orders model_adv350B2Span11_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_73.orders model_adv350B2Span11_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_73.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_73_0_valid
    · exact cap_adv350B2Span11_73_1_valid
    · exact cap_adv350B2Span11_73_2_valid
    · exact cap_adv350B2Span11_73_3_valid
    · exact cap_adv350B2Span11_73_4_valid
    · exact cap_adv350B2Span11_73_5_valid
    · exact cap_adv350B2Span11_73_6_valid
  have hExtra : model_adv350B2Span11_73.extra.eval (chartPoint p X)≤model_adv350B2Span11_73.extra.bound := by
    simp only [model_adv350B2Span11_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_73.signs i (model_adv350B2Span11_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_73 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_73 valid_adv350B2Span11_73
private def cap_adv350B2Span11_74_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_74_0_valid : cap_adv350B2Span11_74_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_74_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_74 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 60174304066660794116901946072143016839064090577722517347633093454034114013304609084901938862815364138800527645770169119554588472732643793966293433251899535837108494777207809244255968491956047330412146602248398688851333898981376719776 j.val
  caps := ![cap_adv350B2Span11_74_0,cap_adv350B2Span11_73_6,cap_adv350B2Span11_73_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_74_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 4841644551118563955550778012966160598544722450289952903010381453463947796594426647692914615082925932198411326425466218593278367481138429886451384724977556307923766214565954696737625308630700516086086570265011097091653095542539970745885396020625664 (-304107149815312699/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_74_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3838019064042449011557450785051542643563407760757751572428497898752381802896758041273681694605019806749562790160983129801639943641687652446800495041098269804402327053006522725388409844570103593645976018576982586986657322790000599426552883376177282 (-110512611253618233/25000000000000000:ℚ) true)

private def tree_adv350B2Span11_74 : ChartTree 9 3 :=
  .split 0 true
    (.leaf leaf_adv350B2Span11_74_0)
    (.leaf leaf_adv350B2Span11_74_1)

private theorem support_adv350B2Span11_74 : ∀ j, ((model_adv350B2Span11_74.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_74_0_valid : leaf_adv350B2Span11_74_0.Valid model_adv350B2Span11_74 ((tailRatioRanges (1:ℚ)).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_74) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true false) leaf_adv350B2Span11_74_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_74_1_valid : leaf_adv350B2Span11_74_1.Valid model_adv350B2Span11_74 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_74) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B2Span11_74_1 (by decide +kernel)

private theorem valid_adv350B2Span11_74 : tree_adv350B2Span11_74.Valid model_adv350B2Span11_74 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B2Span11_74_0_valid,leaf_adv350B2Span11_74_1_valid⟩

theorem middlePrimal_replay_adv350B2Span11_74 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_74.orders model_adv350B2Span11_74.signs := by
    simpa only [model_adv350B2Span11_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_74.orders model_adv350B2Span11_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_74.orders model_adv350B2Span11_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_74.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_74_0_valid
    · exact cap_adv350B2Span11_73_6_valid
    · exact cap_adv350B2Span11_73_4_valid
  have hExtra : model_adv350B2Span11_74.extra.eval (chartPoint p X)≤model_adv350B2Span11_74.extra.bound := by
    simp only [model_adv350B2Span11_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_74.signs i (model_adv350B2Span11_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_74 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_74 valid_adv350B2Span11_74
private def model_adv350B2Span11_75 : ChartReplay 64 28 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 38290361062277580730427899408640506491692846417303446245879974812193850461568241171881285009836081679596812611662416179234468465191792593363428909146249839230089398560902314328272574577071994380141761445859479231215348519506688559481506715925231874943113557447413810451837689699414694033477467181867409561689973915099993508175173400022486335958633618001890071001976317458429112619830360903491180675793451455869608764731188591197944816529971610844074568972858895467522360716051202256519601921870054312988059840652923303390812325888829273361518970250964691221056841939201992777145212129011770610615338828377941061942817739158567251176402238649933354640667171083815512623446393108329263425583058890528071602548999938472145100780 j.val
  caps := ![cap_adv350B2Span11_73_0,cap_adv350B2Span11_73_5,cap_adv350B2Span11_73_4,cap_adv350B2Span11_74_0,cap_adv350B2Span11_73_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_75_0 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4224408542864684566646773179299671492398641553793565196218350794472459257679375706498932831436390307862555867811370729773227346992494522481579818712291244977549545275191444827942650815185342723908182338405584596294914453690208993297315700984131714 (-608191890667119471/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_75_1 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4085467308455286993081473963139653284428139143205267588107943607487961437213254687422482535296266919400199261129326748932168810424012854205152049906617669611025986369011488919556940144275894058169910392392483142806200531112296656748778170450616450 (-588188390091415833/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_75_2 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4155330049188422393351784699680618415480131751606162586092552826341815550712081376340201380646759817333413626083436433637505005480129881799569098441441574239494242408100513784473238949565140855811855605894528115752654066179400972303149552342823042 (-119649319736452551/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_75_3 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4000048715176595273896391286613817690032350236193289589172203470268033615757116417158978039438371054949823081344819881374940655785045669962889129746081412609205151260516988359888187000746933560709977593679687057783240803140371886612243516269199488 (-1151781224999314641/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_75_4 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4190857151946012186143613435450302945034077815300048182717019448993520174487050765805655401387357076114945884616355578310130150847229753957406035251437178836683465359216609633276895267135478077506857972262746424152769588478240626795744662022312066 (-301680732440024373/62500000000000000:ℚ) true)

private def tree_adv350B2Span11_75 : ChartTree 28 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B2Span11_75_0)
          (.leaf leaf_adv350B2Span11_75_1))
        (.leaf leaf_adv350B2Span11_75_2))
      (.leaf leaf_adv350B2Span11_75_3))
    (.leaf leaf_adv350B2Span11_75_4)

private theorem support_adv350B2Span11_75 : ∀ j, ((model_adv350B2Span11_75.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_75_0_valid : leaf_adv350B2Span11_75_0.Valid model_adv350B2Span11_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B2Span11_75_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_75_1_valid : leaf_adv350B2Span11_75_1.Valid model_adv350B2Span11_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_75_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_75_2_valid : leaf_adv350B2Span11_75_2.Valid model_adv350B2Span11_75 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_75_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_75_3_valid : leaf_adv350B2Span11_75_3.Valid model_adv350B2Span11_75 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_75) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_75_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_75_4_valid : leaf_adv350B2Span11_75_4.Valid model_adv350B2Span11_75 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_75) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_75_4 (by decide +kernel)

private theorem valid_adv350B2Span11_75 : tree_adv350B2Span11_75.Valid model_adv350B2Span11_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_75_0_valid,leaf_adv350B2Span11_75_1_valid⟩,leaf_adv350B2Span11_75_2_valid⟩,leaf_adv350B2Span11_75_3_valid⟩,leaf_adv350B2Span11_75_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_75 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_75.orders model_adv350B2Span11_75.signs := by
    simpa only [model_adv350B2Span11_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_75.orders model_adv350B2Span11_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_75.orders model_adv350B2Span11_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_75.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_73_0_valid
    · exact cap_adv350B2Span11_73_5_valid
    · exact cap_adv350B2Span11_73_4_valid
    · exact cap_adv350B2Span11_74_0_valid
    · exact cap_adv350B2Span11_73_6_valid
  have hExtra : model_adv350B2Span11_75.extra.eval (chartPoint p X)≤model_adv350B2Span11_75.extra.bound := by
    simp only [model_adv350B2Span11_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_75.signs i (model_adv350B2Span11_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_75 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_75 valid_adv350B2Span11_75
private def cap_adv350B2Span11_76_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_1_valid : cap_adv350B2Span11_76_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(750169/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_2_valid : cap_adv350B2Span11_76_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_3_valid : cap_adv350B2Span11_76_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_3) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_4_valid : cap_adv350B2Span11_76_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_5_valid : cap_adv350B2Span11_76_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_6_valid : cap_adv350B2Span11_76_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_6) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_7_valid : cap_adv350B2Span11_76_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_76_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_76_13_valid : cap_adv350B2Span11_76_13.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_76_13) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_76 : ChartReplay 64 115 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 8109990967050812961874751024839782549399563558173199720182178945341288978001490192741458456587511779671180575174287888145739253101028499295495308561626668638651944423813337690804632950751275441650448325362539471651443651973701193557207127105065763452075931773021535624651352309011745500021522393149225895987750791730142678574570929627026568882726871450532903542902748729455047525431452778052984446758286826334790373788368781768795108938908349820589365145817600125496100176347841420582340479618837572391146826798068711425974723301148089569713164007952767336029579680689029093024355801227820888104453365770269126910209413452108196461846415419576555125210696357385850405182302643494554331492876429288626478258545980091404462199710038164482840476867044155981335527001848827992324111955196343018497294033798903803497696862024518752704434742847122311665159691759993884262716613303619618984539349827372223025959636100645978493679783725820608857589208852704811416398412507947390537824465723107573826560930724214961833382379201619551348321283693896216016856719272027953553229079927831971125138082233083882155557948291875936815867777357868526164806304749210323588099622234084245351453832768224040380301125228719728511014321857858095576836348116440365072150373901040857845486381416089050577590969336243541821055445652001471347993503070945856358956479877411677949539902580710590212566594249905911799413800692450582892307003811990288273493674748798183618257031511029243874650620004620543145850876910506606286115218184601712443267211590030974488628109649807468968620117096348399553060957741370740739366919339264029825655621393866940438279489054497161454651637844897063266841852775559402229511208845307845839409943447237464766345079042312922073799047270648254120733536731999389381011767406687005564372619430609259720214391827891706515407556018485955960019170433791788234640552319224688245456307831111259436337197777497540535561883530795606296552048855804989340358019206333452900750550645857740902359715131579447691884884701685606231688903499012841537007173947074690400931858907896647742592953397492106074965448942664802873846708297588573843015375729397935544326582034383859243316734490496282229939546755097470021947217577181241868668791453332301063769718739999441787891683714074975039814043860868056922134515606929691222135480960470616851077525888177374907268296313709040062811893478368131218272804456364846554073211367773384351777821485463141482454576814759501726106070679768191182735593935947528766802204743368435853565715496056668451092405221075502480527403333070298645111385997632576153576901098725545454861980730390377387138883529234845338539895239835950766897404879521255111459939856720372780067540317181448960819438181372849270012942252095791990033790810718877030775711599409348826781165712895579245027112671484443774050177474909970061516138356694589870666931382925888517148667292601768233751378473216577077579649784469494883434838199322540070550246645068849923573461989050210858811120 j.val
  caps := ![cap_adv350B2Span11_73_0,cap_adv350B2Span11_76_1,cap_adv350B2Span11_76_2,cap_adv350B2Span11_76_3,cap_adv350B2Span11_76_4,cap_adv350B2Span11_76_5,cap_adv350B2Span11_76_6,cap_adv350B2Span11_76_7,cap_adv350B2Span11_73_5,cap_adv350B2Span11_73_6,cap_adv350B2Span11_73_4,cap_adv350B2Span11_73_2,cap_adv350B2Span11_73_1,cap_adv350B2Span11_76_13]
  extra := asRow 0 0

private def leaf_adv350B2Span11_76_0 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4219847673086457529501866012282842337028914996142274032931791077788548558018975685291383207678163856618495712984433332631644620006091939904697888729959162663268534448989564416511461838092394733488106854184140965348317966271205484897260411211620480 (-1215070521599979531/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_1 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4161413674668895736421259998555445118347417833986952216449013615902874487678817266308350345135102169521544468317791493039268350453799415379726574705474565791681111389829246944956929059753151744380862560776510446716494586882211289066890041000026240 (-74890306532588193/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_2 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4207493900049910567546478189420769043230347007175222142019360136316893924162945553022463743019828069690013328787746580152014500662216004906824355118075648845660160122475720523858609289665439475455228564748992766062521301771009135703269653105242242 (-605756667116739933627/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_3 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4194713035479550572223941156211473750284358244711272603909449809623736732154865221161663063281234455541143552454971892451067609057571063224708812658426365982397270263978094961839279908016139232302770918069381237222534346392183174162709789406146688 (-1207833218083054863/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_4 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4199775230546018462586984272614908767311781069129511485794770141566395778768047444188606856823478284193851358703073885578177087960064454350031461899179248241174688132472958644640158909659939107744115162530638539226916109402225391941647006104146048 (-1209290802972926691/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_5 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3884662918971561860376496658311805252384893319463994250882382389449526358776202710549280143132044445842812567205764361097949102017594059699905895984167841862547479412887874485478280489291481526360766275453147682149184275444367594195635865436491904 (-1118556832551770409/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_6 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3465998010258088776153593327103524296293270907507421128667076975210149330346145711862051336252129425792582554631697346600919685875661938842157022487088883381875146166385169298328377467224939885871911350845372684739576737140265112296900290779644034 (-49900284356422437/12500000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_7 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4059239585326151929901178386286621899179983625787886662335468056987636152499040124060769739312900131472408829816365239658105859696993927220754720537952216147404252881687097126651553038540863770412919114282786266710724888353673340667801035447533698 (-1168824737473457991/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_8 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4149934609681898943125149673890137590429443008822715899104926555990871283728022181834914398312855881975614592014688312134849999317669618921357880556983632641924813883762684593163599777012615015232286946373965445593987645859822249363502375228977282 (-597469810189327863/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_9 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4186243589225606426545132308261077642980336575689404354208715292399453170804702851419821768539119958719665020751346536144228881931348159808606572702856745353251882710262633499003998095141293816981797957835734182285077563472727716669306413919371394 (-1205394481171292643/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_10 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4071414988976620500202911797272767470103359435128907213773303716987909883124727083634592945478859993697245800187148300956321140528184700164526262442862832774345169433301876548304327413043207944576065718654439042012691418224808967269259040662831234 (-1175601907166433699/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_11 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3722572630581165858831183277618658203083200441706916051593367581989434961030385455231293901031902867848559041104612818675879528427961810582243317724667080459857286288990370430824142135073296273678174548781538515908645198143251393906996529352781954 (-11716528645565181/2500000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_12 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4149782391414923334370279908154614214312943665663911717735069956244035192485296888686291051739620684740982643083405597111776046101111015034759727667059317587876184948593211158001506445263676323740031296686154155755210055502667947900723821233442946 (-597447887003164299/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_13 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 4051092183331771602640915670695182834981817151100539999577429818719913717807136361923262838948920609056692279074387595196041341212711794623813847155467249400731386539822152804821643467969326833958303636610246911137528510780069390990680045516374146 (-1166478776637519957/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_14 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3903511129690282972755461269466807370509520695220518438727787465276583182579621938073991637669477975849645987860147571515097260578350673195324320442877613002638025795304660640101795408133206140740627566939048942019225882688234780756463792994848898 (-1175299433632842747/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_15 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3518269513086964161876448938720837375495745125095896243861626311546208151775379339645556731067142225080412358702198824522656519172969714176654030690555734904586351978119829734381387138858553767011293436820478905914034168662665858323669317964399117 (-585134814585743247/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_16 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3695204234186175826079712559725891504499252508355169559995984981750966001234975695567054687920214847511849037405268009769482946659467965508988426867011980369657628750350158124284766721304844823624713837400128964959473386216558661518195531735924866 (-1177583542878062384961/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_17 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 3252499752954807885422435857700710497912989235076757414817080041409118765489823349301718274300203720111507868739933436130910469396738538308966449320764793231118719008384090691494667417956845856560217788257333867234737023921983666614991738871087629 (-591117884019890799/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_18 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 2335998255942456892106960026175681228592712680013399409753235370529579502837995203998804337970090032376115639912133111989560759715745077149883219313177006440496627549037028100984995985702324730323730656328134355751540756239454904388361094093054082 (-608229832077146162973/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_76_19 : ReplayLeaf 115 14 := (decodeReplayLeaf 16 2131935030686249560861716689080316703751724081739812683311954356156733425581055825987151026965165785677589922430327210551838660683693693845142965900507270434646443114750253656451834621287257706815073389575112074439159306291389611337972119704044045 (-601623646454051757051/125000000000000000000:ℚ) true)

private def tree_adv350B2Span11_76 : ChartTree 115 14 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.leaf leaf_adv350B2Span11_76_0)
                      (.leaf leaf_adv350B2Span11_76_1))
                    (.leaf leaf_adv350B2Span11_76_2))
                  (.leaf leaf_adv350B2Span11_76_3))
                (.leaf leaf_adv350B2Span11_76_4))
              (.leaf leaf_adv350B2Span11_76_5))
            (.leaf leaf_adv350B2Span11_76_6))
          (.leaf leaf_adv350B2Span11_76_7))
        (.leaf leaf_adv350B2Span11_76_8))
      (.split 2 true
        (.leaf leaf_adv350B2Span11_76_9)
        (.split 1 true
          (.leaf leaf_adv350B2Span11_76_10)
          (.leaf leaf_adv350B2Span11_76_11))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B2Span11_76_12)
          (.leaf leaf_adv350B2Span11_76_13))
        (.split 2 true
          (.leaf leaf_adv350B2Span11_76_14)
          (.leaf leaf_adv350B2Span11_76_15)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_76_16)
          (.leaf leaf_adv350B2Span11_76_17))
        (.split 1 true
          (.leaf leaf_adv350B2Span11_76_18)
          (.leaf leaf_adv350B2Span11_76_19))))

private theorem support_adv350B2Span11_76 : ∀ j, ((model_adv350B2Span11_76.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_76_0_valid : leaf_adv350B2Span11_76_0.Valid model_adv350B2Span11_76 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B2Span11_76_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_1_valid : leaf_adv350B2Span11_76_1.Valid model_adv350B2Span11_76 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_76_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_2_valid : leaf_adv350B2Span11_76_2.Valid model_adv350B2Span11_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_76_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_3_valid : leaf_adv350B2Span11_76_3.Valid model_adv350B2Span11_76 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_76_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_4_valid : leaf_adv350B2Span11_76_4.Valid model_adv350B2Span11_76 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B2Span11_76_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_5_valid : leaf_adv350B2Span11_76_5.Valid model_adv350B2Span11_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B2Span11_76_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_6_valid : leaf_adv350B2Span11_76_6.Valid model_adv350B2Span11_76 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B2Span11_76_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_7_valid : leaf_adv350B2Span11_76_7.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_76_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_8_valid : leaf_adv350B2Span11_76_8.Valid model_adv350B2Span11_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_76_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_9_valid : leaf_adv350B2Span11_76_9.Valid model_adv350B2Span11_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B2Span11_76_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_10_valid : leaf_adv350B2Span11_76_10.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_76_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_11_valid : leaf_adv350B2Span11_76_11.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_76_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_12_valid : leaf_adv350B2Span11_76_12.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B2Span11_76_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_13_valid : leaf_adv350B2Span11_76_13.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_76_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_14_valid : leaf_adv350B2Span11_76_14.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_76_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_15_valid : leaf_adv350B2Span11_76_15.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_76_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_16_valid : leaf_adv350B2Span11_76_16.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B2Span11_76_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_17_valid : leaf_adv350B2Span11_76_17.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_76_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_18_valid : leaf_adv350B2Span11_76_18.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_76_18 (by decide +kernel)
private theorem leaf_adv350B2Span11_76_19_valid : leaf_adv350B2Span11_76_19.Valid model_adv350B2Span11_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_76_19 (by decide +kernel)

private theorem valid_adv350B2Span11_76 : tree_adv350B2Span11_76.Valid model_adv350B2Span11_76 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_76_0_valid,leaf_adv350B2Span11_76_1_valid⟩,leaf_adv350B2Span11_76_2_valid⟩,leaf_adv350B2Span11_76_3_valid⟩,leaf_adv350B2Span11_76_4_valid⟩,leaf_adv350B2Span11_76_5_valid⟩,leaf_adv350B2Span11_76_6_valid⟩,leaf_adv350B2Span11_76_7_valid⟩,leaf_adv350B2Span11_76_8_valid⟩,⟨leaf_adv350B2Span11_76_9_valid,⟨leaf_adv350B2Span11_76_10_valid,leaf_adv350B2Span11_76_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B2Span11_76_12_valid,leaf_adv350B2Span11_76_13_valid⟩,⟨leaf_adv350B2Span11_76_14_valid,leaf_adv350B2Span11_76_15_valid⟩⟩,⟨⟨leaf_adv350B2Span11_76_16_valid,leaf_adv350B2Span11_76_17_valid⟩,⟨leaf_adv350B2Span11_76_18_valid,leaf_adv350B2Span11_76_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_76 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_76.orders model_adv350B2Span11_76.signs := by
    simpa only [model_adv350B2Span11_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_76.orders model_adv350B2Span11_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_76.orders model_adv350B2Span11_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_76.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_73_0_valid
    · exact cap_adv350B2Span11_76_1_valid
    · exact cap_adv350B2Span11_76_2_valid
    · exact cap_adv350B2Span11_76_3_valid
    · exact cap_adv350B2Span11_76_4_valid
    · exact cap_adv350B2Span11_76_5_valid
    · exact cap_adv350B2Span11_76_6_valid
    · exact cap_adv350B2Span11_76_7_valid
    · exact cap_adv350B2Span11_73_5_valid
    · exact cap_adv350B2Span11_73_6_valid
    · exact cap_adv350B2Span11_73_4_valid
    · exact cap_adv350B2Span11_73_2_valid
    · exact cap_adv350B2Span11_73_1_valid
    · exact cap_adv350B2Span11_76_13_valid
  have hExtra : model_adv350B2Span11_76.extra.eval (chartPoint p X)≤model_adv350B2Span11_76.extra.bound := by
    simp only [model_adv350B2Span11_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_76.signs i (model_adv350B2Span11_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_76 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_76 valid_adv350B2Span11_76
private def model_adv350B2Span11_77 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 34016845730248203040336504964146074987398822115594542499320958795810623790990613854974780007022425136183658454235958590005345603808953862320380198304753861986474169881867050479559795512000625173375529792094937761070055952887897054730837271051733035177945846192335841316691093656749509803748292915821256304643366850918141715594291698506516308206452005492949235402470050160645319305010837699695693073719420014091235889110665793881095725023356 j.val
  caps := ![cap_adv350B2Span11_73_4,cap_adv350B2Span11_73_0,cap_adv350B2Span11_73_5,cap_adv350B2Span11_73_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_77_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4221393271947522736658998234788586152571287863175965770634434367201180191022202675255658941099173246988480312564643997795649928400892726532593188889368754639479099972632014486545044813793010098733948401830928117868874824184825130676135387599364352 (-607757779138380341391/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_77_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4055626068489089845876993128967143237874113526476251690250982907350302010884321505941855604953731786818984684565094026611985242943014154205445925811230582605860160747729709717139079604958743253918652903728426135110382475220781417902830137193951360 (-583892118614995017/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_77_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4012583436245429124080226048812046207206995926417409390493719783657175747760230498227505329784778319900852342749581720512717072286467130436306252796874253325601121518986224974848412038860917441840517073391419299386978549466417235126322290582626432 (-115539049924473171/25000000000000000:ℚ) true)

private def tree_adv350B2Span11_77 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_77_0)
      (.leaf leaf_adv350B2Span11_77_1))
    (.leaf leaf_adv350B2Span11_77_2)

private theorem support_adv350B2Span11_77 : ∀ j, ((model_adv350B2Span11_77.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_77_0_valid : leaf_adv350B2Span11_77_0.Valid model_adv350B2Span11_77 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_77_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_77_1_valid : leaf_adv350B2Span11_77_1.Valid model_adv350B2Span11_77 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_77_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_77_2_valid : leaf_adv350B2Span11_77_2.Valid model_adv350B2Span11_77 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_77) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_77_2 (by decide +kernel)

private theorem valid_adv350B2Span11_77 : tree_adv350B2Span11_77.Valid model_adv350B2Span11_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_77_0_valid,leaf_adv350B2Span11_77_1_valid⟩,leaf_adv350B2Span11_77_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_77 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_77.orders model_adv350B2Span11_77.signs := by
    simpa only [model_adv350B2Span11_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_77.orders model_adv350B2Span11_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_77.orders model_adv350B2Span11_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_77.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_73_4_valid
    · exact cap_adv350B2Span11_73_0_valid
    · exact cap_adv350B2Span11_73_5_valid
    · exact cap_adv350B2Span11_73_6_valid
  have hExtra : model_adv350B2Span11_77.extra.eval (chartPoint p X)≤model_adv350B2Span11_77.extra.bound := by
    simp only [model_adv350B2Span11_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_77.signs i (model_adv350B2Span11_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_77 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_77 valid_adv350B2Span11_77
private def model_adv350B2Span11_78 : ChartReplay 64 23 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 13041335593203177394839463842699525703067161684758269022500117630056911403646377461228398075037122390798245855343571641391476096435665481418899265816830220258550785767530483599708406329604568833728749194246653545915738367075047542299570600960729010504342053019694767562282275247272557083684920676766261853287903615092023283703224380730124086392935650761633382953213910408103079904680793005553796347732613134159167308414507086218209644289955685381660996135619268134336780878325959284429578280235369014714788163037655520232008436535515125154094299492286338361755180622346355249346549512868136781703 j.val
  caps := ![cap_adv350B2Span11_73_0,cap_adv350B2Span11_73_2,cap_adv350B2Span11_73_3,cap_adv350B2Span11_73_4,cap_adv350B2Span11_73_5,cap_adv350B2Span11_73_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_78_0 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 4220725324439253769465029646567957446056118825969840001604206188271324021639447150485988909005855134874153935188589080389166856092583840260499635134895171594519820305361216083869374133546192251709575110163520262428506199382701507398842722895573122 (-1215323228347947903/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_78_1 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3911319661107430323649264880026562973931122424466265479213222205686284166506861468583046748935750167457188863365098455992830389941387454921059566328465306659612965148511496804726800005350354512967676797574560406358362182383967822821802938583044226 (-70389525284562207/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_78_2 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 4010240905471909076990870407949054232644091827635331342760495144499067639826531412439313097372920408659559004749051306651489199077422716036362560913558640212560327749749852314100114374715511736329387299630573993692033430955874943301607250583044224 (-4618863806031663/1000000000000000:ℚ) true)
private def leaf_adv350B2Span11_78_3 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 4175242797992580180780870719657081853079904163074412449315849121796414944519391989206061179523640640922048497059673554122506942010483949624476107372213443445023043152402950057287566462103698484562332517273666048574832279749577058673043058787287172 (-1202226910216917243/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_78_4 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 4165675030783201886477422643468918988296731904320451424424621382973546820011377168969419688723071298011161043674756704796930963795860097646203021844223974906144092265954273915738489660722248203732177581206570266167438840803642551192663075726413962 (-1199471942118710313/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_78 : ChartTree 23 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_78_0)
          (.leaf leaf_adv350B2Span11_78_1))
        (.leaf leaf_adv350B2Span11_78_2))
      (.leaf leaf_adv350B2Span11_78_3))
    (.leaf leaf_adv350B2Span11_78_4)

private theorem support_adv350B2Span11_78 : ∀ j, ((model_adv350B2Span11_78.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_78_0_valid : leaf_adv350B2Span11_78_0.Valid model_adv350B2Span11_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B2Span11_78_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_78_1_valid : leaf_adv350B2Span11_78_1.Valid model_adv350B2Span11_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_78_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_78_2_valid : leaf_adv350B2Span11_78_2.Valid model_adv350B2Span11_78 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_78) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_78_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_78_3_valid : leaf_adv350B2Span11_78_3.Valid model_adv350B2Span11_78 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_78) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_78_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_78_4_valid : leaf_adv350B2Span11_78_4.Valid model_adv350B2Span11_78 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_78) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_78_4 (by decide +kernel)

private theorem valid_adv350B2Span11_78 : tree_adv350B2Span11_78.Valid model_adv350B2Span11_78 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_78_0_valid,leaf_adv350B2Span11_78_1_valid⟩,leaf_adv350B2Span11_78_2_valid⟩,leaf_adv350B2Span11_78_3_valid⟩,leaf_adv350B2Span11_78_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_78 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_78.orders model_adv350B2Span11_78.signs := by
    simpa only [model_adv350B2Span11_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_78.orders model_adv350B2Span11_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_78.orders model_adv350B2Span11_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_78.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_73_0_valid
    · exact cap_adv350B2Span11_73_2_valid
    · exact cap_adv350B2Span11_73_3_valid
    · exact cap_adv350B2Span11_73_4_valid
    · exact cap_adv350B2Span11_73_5_valid
    · exact cap_adv350B2Span11_73_6_valid
  have hExtra : model_adv350B2Span11_78.extra.eval (chartPoint p X)≤model_adv350B2Span11_78.extra.bound := by
    simp only [model_adv350B2Span11_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_78.signs i (model_adv350B2Span11_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_78 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_78 valid_adv350B2Span11_78

private def model_adv350B2Span11_79 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 806106783330096525114567946100315234734465521438196639691474660519259944867693299286412045575461171639529091799431803499359928444 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_79_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 936248240764807238370687572930027944412675019370114153636298153593673738031509522818956234787300405715245369242557577728499479659384653624225009981408472698257926089426581808024825480405992246931744118550021486789663501540841906210 (-607051449125665089/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_79 : ChartTree 5 0 :=
  .leaf leaf_adv350B2Span11_79_0

private theorem support_adv350B2Span11_79 : ∀ j, ((model_adv350B2Span11_79.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_79_0_valid : leaf_adv350B2Span11_79_0.Valid model_adv350B2Span11_79 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_79) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_79_0 (by decide +kernel)

private theorem valid_adv350B2Span11_79 : tree_adv350B2Span11_79.Valid model_adv350B2Span11_79 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_79_0_valid

theorem middlePrimal_replay_adv350B2Span11_79 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_79.orders model_adv350B2Span11_79.signs := by
    simpa only [model_adv350B2Span11_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_79.orders model_adv350B2Span11_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_79.orders model_adv350B2Span11_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_79.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_79.extra.eval (chartPoint p X)≤model_adv350B2Span11_79.extra.bound := by
    simp only [model_adv350B2Span11_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_79.signs i (model_adv350B2Span11_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_79 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_79 valid_adv350B2Span11_79

private def model_adv350B2Span11_80 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 44258755391356664256752518920933071153277637139481152639708089681706152109924493528165798741195698318558965849940467824201856146404598044911471030066380924 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_80_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4211670994341207757130593683647577624581932599777013400700925711232223488881647764510884120769928001209992834815553122397151689147126564858197748273296208186311118189929230658468285453509429298070193782791400622311906594468114860297859705941909538 (-30317902498775817/6250000000000000:ℚ) true)

private def tree_adv350B2Span11_80 : ChartTree 6 0 :=
  .leaf leaf_adv350B2Span11_80_0

private theorem support_adv350B2Span11_80 : ∀ j, ((model_adv350B2Span11_80.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_80_0_valid : leaf_adv350B2Span11_80_0.Valid model_adv350B2Span11_80 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_80) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_80_0 (by decide +kernel)

private theorem valid_adv350B2Span11_80 : tree_adv350B2Span11_80.Valid model_adv350B2Span11_80 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_80_0_valid

theorem middlePrimal_replay_adv350B2Span11_80 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_80.orders model_adv350B2Span11_80.signs := by
    simpa only [model_adv350B2Span11_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_80.orders model_adv350B2Span11_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_80.orders model_adv350B2Span11_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_80.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_80.extra.eval (chartPoint p X)≤model_adv350B2Span11_80.extra.bound := by
    simp only [model_adv350B2Span11_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_80.signs i (model_adv350B2Span11_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_80 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_80 valid_adv350B2Span11_80
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_73 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_74 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_75 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_76 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_77 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_78 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_79 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_80 p ha hb X h

#print axioms solution
