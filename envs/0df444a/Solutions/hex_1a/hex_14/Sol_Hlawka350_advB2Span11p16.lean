-- Prove2me | solution 1 for Hlawka350.advB2Span11p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:35:07.185845+00:00
-- url     : https://prove2.me/submissions/efc51a18-6d63-4596-8853-e006de75e134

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
private def cap_adv350B2Span11_36_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_0_valid : cap_adv350B2Span11_36_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_1_valid : cap_adv350B2Span11_36_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_2_valid : cap_adv350B2Span11_36_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(750169/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_3_valid : cap_adv350B2Span11_36_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_4_valid : cap_adv350B2Span11_36_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_4) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_5_valid : cap_adv350B2Span11_36_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_6_valid : cap_adv350B2Span11_36_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_7_valid : cap_adv350B2Span11_36_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_8_valid : cap_adv350B2Span11_36_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_9_valid : cap_adv350B2Span11_36_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_9) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_10_valid : cap_adv350B2Span11_36_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_10) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_36_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_36_11_valid : cap_adv350B2Span11_36_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_36_11) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_36 : ChartReplay 64 94 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1797006129313740814287422721508496442963044055136150576313046890835147834768993956469784720493549944405055343763225470104640956509731321444902247682446711458226709557111916683257916881795021677595098529432061134617271646636241897103203081482729930138744548429609820359771265774302549672377186304837698246313070994199963187616169986215678846037640189829346616099571885350061810418156495166305499391876204223870410051550001154166767636858925727886207042832398978917729409268511990021338065877757207301228336751500808703944074106327112029621866765354780270057688662733764217851860955798740859899791149211352783674429914248917075039419816924978892999877317903690329880383809684872237578041414197090029203110438177956957182174818352183047191252624569454916316383668988100992000777483091401018723075030147182916629567546951763259027739620647121677464346384316708124401488151719409207297729728942812512730984055783966457567364193109552958143812392529856703986225034851116111692241836144662888164386882607810920022481732700225655753709491019993998333776453949821956628521629049963128900205772811418603052804336415538730733557978176876271737795663224382976922284632303585089462967029867163056389894346915415171704350913535655131976601226616730504672068972947666233339310779280235750230044411048850962127682418089436282151993556523251178330126150161812162645032016088807084082586144907414182048211978450325729747309175406360669956740169382837721423188115558008354963457983032380035227310291255772264712222244110783665742704149129939312457360978613721925847041129199489832944459281929135795637055186542905525759855596249854868555530784403780244614789310800133204507219267262889883556262005605601149659137610939349926104948518480659046487602445424108516742670689941208830232398935066755720502973420209543048616446792009204298664381304011875196230007705042469804331335273426074214076038156350093888224206089443021955091304243983839982553552934151111618881497534574598991322582613673898985074356354970928258475408621449485760310833527530178628832992956299848883080450149869949545451270677793713891757893929220191318953685988028674295249300972334517792120306854802905068179051131435854719200411853638279604469019250243598178035523596583245323964275046926507822223279942120444544957397177454457053045246948420618146588362488584752790883360538245811443889044999533554147344462641802922541724746729460371318773207573584579859930599986056910294153520125 j.val
  caps := ![cap_adv350B2Span11_36_0,cap_adv350B2Span11_36_1,cap_adv350B2Span11_36_2,cap_adv350B2Span11_36_3,cap_adv350B2Span11_36_4,cap_adv350B2Span11_36_5,cap_adv350B2Span11_36_6,cap_adv350B2Span11_36_7,cap_adv350B2Span11_36_8,cap_adv350B2Span11_36_9,cap_adv350B2Span11_36_10,cap_adv350B2Span11_36_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_36_0 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4224999000752102531876926968999113488575535300844915588364682440236305904156915866705103399510207594831539545887403778544405905179975297932167222794946223838802571299295984939114223525267128363081627737410692550426869093843784024908556616396882048 (-608276911906098291/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_1 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4169420970219392525547908668032122468474366750361258410530704214096861732334644405056983548117700300831375265782043583446722885157358610022483674259620057429260492009200528696965627683918160695869100586969544376838364206738508656277826497411137664 (-6002752787333367/1250000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_2 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4192533636637253657271935495329698574308016722513622231738071995664426241142419169546429483869842730955683057441507241134670239366979278291173947077231371959285996581426651604489419374613372683069188163982690854965524935610806891452311104827797632 (-603602828416989453/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_3 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4203798491660594427907879360651605195862063253114914890964130440679009724595258280742290846248182595242012899353494276774282462923979109491612040932162188617893316758029700352820129270249738133254221808186863763349539880014451517290620998331048064 (-1210449274835141007/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_4 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3880786015564401334914499758669324204248995660456019046098216658396354244822872775613292492240170444987015766472223976433631336243970224636190470849235049397389459598756032965039637411563666233978597939807190960075030972544880407384485802540564608 (-279360124263870987/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_5 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3486200453033038306614985103294206943307149081608982782883169456997656252970346652875534264778940358615754613436930661999201265699970933396692170795638027433775295160113732788086993519462131790203450465328093582406815724043055710070724133598064770 (-250955704326114543/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_6 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4037573591523980204082178971045593246736337093402321604086332477631378010615750623059667443585063515823602313218621010426980386577427713720485239341166004761634350138987214570568807302571660117466243814694725274857598408316077140858469601673801856 (-1162586198961940593/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_7 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4153238923396567558321089353498095747883414728255713202999976766006622447469747718130857786116259412232756517163052759237902876638527809122583661219172300614911067673820766847880773333580590498204242193514077193927530897503736491330012371460915330 (-149486383202037801/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_8 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4171971199223723379849037245460297379216806825571456437930534846640169019173844279822413301331735995295491486225957677003634747593041869689147812328978289849128503614986401085300927259446181274648511673139936992758255499925032657253148250537709698 (-1201284868043715519/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_9 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3979032357889933474480563236857104897782129170962654634039652544494692189889163834390500653190215826573160124547553184128645206606796695591081537419824528723167941174946952552436354160841492889973554848054187464166436952938776324910698822568693890 (-1173339875855268273/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_10 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3755850398485708446830711214560259125860663214824517306081407945176660055055448441826249611109502312039097238615791958439891325688014412003790285213896695354400358832778861431981415057379198673766450178929049954408808991592629077797361552957984898 (-1171608179268106413/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_11 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 4177370988567787534872915657670262151180361482286264726096381483873789150729543386921547954019141644429294321647799368264239060526924437631467032593790625992533398771412486122640353110282762438379295376040324421505001558415960755679648012670611586 (-1202839690336538943/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_12 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3934411385792463963792818538117600465757021957666497977638407461100352332694628797697107052158186113199719999376824256457604763990186510072438854608078605333745711452412533617683574758872094961467049473887794952243307484062872124317327202497728775 (-234040906200875692407/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_13 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3724509324116878933190818084366385938789462120174915307707766561732427285352661295779627917789953409898964820245167076140071273192623724863845839366410241164080806698761911717093003674680278743996031986209900597953719210364598764895570725531681290 (-584062549494628557/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_14 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3674152453072838649476718313760881297329759527961056583724383382392113807385772508060684885358347205956804945056692164706133318772896785500325828595668911509504877445588907798338312697326482515397072184075297544453590151987210532254866319059681543 (-304017441209194384233/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_15 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 3310726704314842907444996671674178118695325795154159637842251535434285442839881199166222958584720182961025027254632255047643007604570155018905920700346807520661772940190546231076732107738207889559767695897255520846442965191674667680330600572387845 (-1180548740266012299/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_36_16 : ReplayLeaf 94 12 := (decodeReplayLeaf 16 2284969712678960630907751004757106402324946257977097490559901479564146451812725524737902532202438907533296317254342703109439225680170722459681381827255915715347358731119926500745226077827920802509966364395278230986873393842607767717643833696977418 (-149633482355844075489/31250000000000000000:ℚ) true)

private def tree_adv350B2Span11_36 : ChartTree 94 12 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 1 true
                    (.leaf leaf_adv350B2Span11_36_0)
                    (.leaf leaf_adv350B2Span11_36_1))
                  (.leaf leaf_adv350B2Span11_36_2))
                (.leaf leaf_adv350B2Span11_36_3))
              (.leaf leaf_adv350B2Span11_36_4))
            (.leaf leaf_adv350B2Span11_36_5))
          (.leaf leaf_adv350B2Span11_36_6))
        (.leaf leaf_adv350B2Span11_36_7))
      (.split 2 true
        (.leaf leaf_adv350B2Span11_36_8)
        (.split 1 true
          (.leaf leaf_adv350B2Span11_36_9)
          (.leaf leaf_adv350B2Span11_36_10))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B2Span11_36_11)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_36_12)
          (.leaf leaf_adv350B2Span11_36_13)))
      (.split 2 true
        (.leaf leaf_adv350B2Span11_36_14)
        (.split 1 true
          (.leaf leaf_adv350B2Span11_36_15)
          (.leaf leaf_adv350B2Span11_36_16))))

private theorem support_adv350B2Span11_36 : ∀ j, ((model_adv350B2Span11_36.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_36_0_valid : leaf_adv350B2Span11_36_0.Valid model_adv350B2Span11_36 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B2Span11_36_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_1_valid : leaf_adv350B2Span11_36_1.Valid model_adv350B2Span11_36 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B2Span11_36_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_2_valid : leaf_adv350B2Span11_36_2.Valid model_adv350B2Span11_36 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_36_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_3_valid : leaf_adv350B2Span11_36_3.Valid model_adv350B2Span11_36 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_36_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_4_valid : leaf_adv350B2Span11_36_4.Valid model_adv350B2Span11_36 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B2Span11_36_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_5_valid : leaf_adv350B2Span11_36_5.Valid model_adv350B2Span11_36 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_36_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_6_valid : leaf_adv350B2Span11_36_6.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_36_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_7_valid : leaf_adv350B2Span11_36_7.Valid model_adv350B2Span11_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B2Span11_36_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_8_valid : leaf_adv350B2Span11_36_8.Valid model_adv350B2Span11_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B2Span11_36_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_9_valid : leaf_adv350B2Span11_36_9.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_36_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_10_valid : leaf_adv350B2Span11_36_10.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_36_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_11_valid : leaf_adv350B2Span11_36_11.Valid model_adv350B2Span11_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B2Span11_36_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_12_valid : leaf_adv350B2Span11_36_12.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_36_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_13_valid : leaf_adv350B2Span11_36_13.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_36_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_14_valid : leaf_adv350B2Span11_36_14.Valid model_adv350B2Span11_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350B2Span11_36_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_15_valid : leaf_adv350B2Span11_36_15.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_36_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_36_16_valid : leaf_adv350B2Span11_36_16.Valid model_adv350B2Span11_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_36_16 (by decide +kernel)

private theorem valid_adv350B2Span11_36 : tree_adv350B2Span11_36.Valid model_adv350B2Span11_36 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_36_0_valid,leaf_adv350B2Span11_36_1_valid⟩,leaf_adv350B2Span11_36_2_valid⟩,leaf_adv350B2Span11_36_3_valid⟩,leaf_adv350B2Span11_36_4_valid⟩,leaf_adv350B2Span11_36_5_valid⟩,leaf_adv350B2Span11_36_6_valid⟩,leaf_adv350B2Span11_36_7_valid⟩,⟨leaf_adv350B2Span11_36_8_valid,⟨leaf_adv350B2Span11_36_9_valid,leaf_adv350B2Span11_36_10_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_36_11_valid,⟨leaf_adv350B2Span11_36_12_valid,leaf_adv350B2Span11_36_13_valid⟩⟩,⟨leaf_adv350B2Span11_36_14_valid,⟨leaf_adv350B2Span11_36_15_valid,leaf_adv350B2Span11_36_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_36 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_36.orders model_adv350B2Span11_36.signs := by
    simpa only [model_adv350B2Span11_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_36.orders model_adv350B2Span11_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_36.orders model_adv350B2Span11_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_36.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_36_0_valid
    · exact cap_adv350B2Span11_36_1_valid
    · exact cap_adv350B2Span11_36_2_valid
    · exact cap_adv350B2Span11_36_3_valid
    · exact cap_adv350B2Span11_36_4_valid
    · exact cap_adv350B2Span11_36_5_valid
    · exact cap_adv350B2Span11_36_6_valid
    · exact cap_adv350B2Span11_36_7_valid
    · exact cap_adv350B2Span11_36_8_valid
    · exact cap_adv350B2Span11_36_9_valid
    · exact cap_adv350B2Span11_36_10_valid
    · exact cap_adv350B2Span11_36_11_valid
  have hExtra : model_adv350B2Span11_36.extra.eval (chartPoint p X)≤model_adv350B2Span11_36.extra.bound := by
    simp only [model_adv350B2Span11_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_36.signs i (model_adv350B2Span11_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_36 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_36 valid_adv350B2Span11_36
private def model_adv350B2Span11_37 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 30435735687610024770638333996791296914249798974818826267503340007851286801072350203742732154785098652030045375154677445521744664349032887564926830023762516507564670309060180156962136325612745649440655550311771341961404244440176113150750825380717331704546828688820197717376177095835633145902678691886803388346471319713881007162131640532132302377794804079248755968435824644355608962281499442324808741741133661351647735600065190355876575479687 j.val
  caps := ![cap_adv350B2Span11_36_7,cap_adv350B2Span11_36_0,cap_adv350B2Span11_36_5,cap_adv350B2Span11_36_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_37_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4219247499693636172053402941323780401927175669933330115066144206301348497873438706112822418870607887483521208004083802289403082098957612667102175496494736382757383862334445475056440188090374890806793635529322366692673762822900009751866055740424448 (-75931105528250083791/15625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_37_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4030895496928656983630361766062712104989338514070200658178814183486612200516196749838455043232606627927199960341688685775679551402056290273119167756941024947200061361140791040271930854556802258576906700712034924600760908348923030949901367304835328 (-2321326565163965666463/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_37_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4064895754615773990579554886249653308261008842903162642110077087799478033166289476129401353645467079754077551061595593628967680370637778691944715480066199330431260436610966642246125694407337429625431333572209406322380973541570399562313992554881152 (-58522668149787091257/12500000000000000000:ℚ) true)

private def tree_adv350B2Span11_37 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_37_0)
      (.leaf leaf_adv350B2Span11_37_1))
    (.leaf leaf_adv350B2Span11_37_2)

private theorem support_adv350B2Span11_37 : ∀ j, ((model_adv350B2Span11_37.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_37_0_valid : leaf_adv350B2Span11_37_0.Valid model_adv350B2Span11_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_37_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_37_1_valid : leaf_adv350B2Span11_37_1.Valid model_adv350B2Span11_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_37_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_37_2_valid : leaf_adv350B2Span11_37_2.Valid model_adv350B2Span11_37 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_37) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_37_2 (by decide +kernel)

private theorem valid_adv350B2Span11_37 : tree_adv350B2Span11_37.Valid model_adv350B2Span11_37 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_37_0_valid,leaf_adv350B2Span11_37_1_valid⟩,leaf_adv350B2Span11_37_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_37 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_37.orders model_adv350B2Span11_37.signs := by
    simpa only [model_adv350B2Span11_37,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_37.orders model_adv350B2Span11_37.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_37.orders model_adv350B2Span11_37.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_37.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_36_7_valid
    · exact cap_adv350B2Span11_36_0_valid
    · exact cap_adv350B2Span11_36_5_valid
    · exact cap_adv350B2Span11_36_6_valid
  have hExtra : model_adv350B2Span11_37.extra.eval (chartPoint p X)≤model_adv350B2Span11_37.extra.bound := by
    simp only [model_adv350B2Span11_37,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_37.signs i (model_adv350B2Span11_37.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_37 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_37,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_37 valid_adv350B2Span11_37
private def model_adv350B2Span11_38 : ChartReplay 64 19 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 119125297451911239022465584242474471635387357290815367728438697764171683206269671364282853254565047215947500092217042600274641494903783818041291710721532590355837364278487519556421622331743744911625901908680449010583825411163193192715270411287447562401437621311040970829062756175271897443944099647056816001441018072464464239523138799912658807392793114082770481684437122851597436370998662192306359877604638339367028436030750328917411958220692593345322127326477658720079484947447920279950755719 j.val
  caps := ![cap_adv350B2Span11_36_0,cap_adv350B2Span11_36_7,cap_adv350B2Span11_36_8,cap_adv350B2Span11_36_9,cap_adv350B2Span11_36_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_38_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 4223836265735369324321719716213365612858748172784029778755525548680115155213297742688338711570288537959332516597530784575490845574587473652110229542561972949157754330192359722732323880120458404665132752128318252789778114575081876295208754741117440 (-1216218986026560939/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_38_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3836295408358480768702116263406623858795727651996003933738590757430581859763824632309125850553367648819926709721643325273325947408316869669178956619943992179459096690969737759704966282261807688933195801337395711175061610723284431035288238499311744 (-1104629782932174381/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_38_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 4006854856486575513537002028516214515608062745546464497466461380499832277602089225483285236878950184401735190931036837884172742158012989220639121806310126557169701858750502454759998140622877883008778325173882818131253323414846431705303625934450822 (-288435246217827591/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_38_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 4017846739669069978688600141361880032286128456655193098697063754341417709957823267593010954555935763040320711849422034859169355022121210249935311274633555400950861489504266504280238081481111122977836039616699790412287810658445790483113097879572608 (-578452993433296527/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_38_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 4170161250056098408759625739151079957119075591292827618239794692618781838186855856482711402570731751283908162963666768978241316259715881874920649767289830731113398423974628596762078010591597581779297344736345312422398109781666282036587117854118018 (-1200763718142472269/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_38 : ChartTree 19 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B2Span11_38_0)
          (.leaf leaf_adv350B2Span11_38_1))
        (.leaf leaf_adv350B2Span11_38_2))
      (.leaf leaf_adv350B2Span11_38_3))
    (.leaf leaf_adv350B2Span11_38_4)

private theorem support_adv350B2Span11_38 : ∀ j, ((model_adv350B2Span11_38.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_38_0_valid : leaf_adv350B2Span11_38_0.Valid model_adv350B2Span11_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B2Span11_38_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_38_1_valid : leaf_adv350B2Span11_38_1.Valid model_adv350B2Span11_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_38_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_38_2_valid : leaf_adv350B2Span11_38_2.Valid model_adv350B2Span11_38 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_38_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_38_3_valid : leaf_adv350B2Span11_38_3.Valid model_adv350B2Span11_38 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_38) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_38_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_38_4_valid : leaf_adv350B2Span11_38_4.Valid model_adv350B2Span11_38 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_38) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B2Span11_38_4 (by decide +kernel)

private theorem valid_adv350B2Span11_38 : tree_adv350B2Span11_38.Valid model_adv350B2Span11_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_38_0_valid,leaf_adv350B2Span11_38_1_valid⟩,leaf_adv350B2Span11_38_2_valid⟩,leaf_adv350B2Span11_38_3_valid⟩,leaf_adv350B2Span11_38_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_38 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_38.orders model_adv350B2Span11_38.signs := by
    simpa only [model_adv350B2Span11_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_38.orders model_adv350B2Span11_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_38.orders model_adv350B2Span11_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_38.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_36_0_valid
    · exact cap_adv350B2Span11_36_7_valid
    · exact cap_adv350B2Span11_36_8_valid
    · exact cap_adv350B2Span11_36_9_valid
    · exact cap_adv350B2Span11_36_11_valid
  have hExtra : model_adv350B2Span11_38.extra.eval (chartPoint p X)≤model_adv350B2Span11_38.extra.bound := by
    simp only [model_adv350B2Span11_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_38.signs i (model_adv350B2Span11_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_38 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_38 valid_adv350B2Span11_38
private def cap_adv350B2Span11_39_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_39_0_valid : cap_adv350B2Span11_39_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_39_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_39 : ChartReplay 64 51 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1094381112462846480402601542884091590373918033080090681979396150297488498292600164852544848426837711807942915383099590893908175165347285473752911211695775169317395075238865020189781930634057863789391427775203391381776328933932547639065921037448140902216616203463674706819375229897910041409416584479387852047721433719378679816136205713787314942456637508819990614040506272331053882451192508516364449138276805110850641724712202848166833516251678153616426398500823174342166513889772964581903864457702309882717910021741542996316978235368609460904214682991825511416388875098693092588096758419971469501627704383223589359852667503116082757139425251872932745469251379863665228757981918974979325915554632594385260990426671129856386801490803183946621291128315111951912329546829625736230875880072244742839138397522423060029576674929405504670224300010531866024364825458359035787614369908534799141476979076193058455141932539969206747542596175662383485620145263647098693907784562984428168312219540941974735137124601432550964574524999965431849499634051183676717331308641431073262705307635457438822465949045098546039277443182694061743556918386108366630764934996763324430717967503699678143469467491389920834395653909422824856657925444080108142791966453001851600713952302606410570641062483494347924904307236734229945841540021426543893577852 j.val
  caps := ![cap_adv350B2Span11_39_0,cap_adv350B2Span11_36_0,cap_adv350B2Span11_36_5,cap_adv350B2Span11_36_6,cap_adv350B2Span11_36_8,cap_adv350B2Span11_36_10]
  extra := asRow 0 0

private def leaf_adv350B2Span11_39_0 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4217265015652559968771144945370818862582082254438084576425085020807438328671687592775444731445370921600555565543523298543406916652508919484763364336855812793285607078252110319831514514777770573351833936034400963823781519171751934757587014026920192 (-24286537140416949/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_1 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4052793568889410333768121892894857421217174942525730463469697759980867404198185267803536868368580072394115001273701282024073597064403195212393197582894337584380582601698163494244222645194829688911988645447677522527750364919315020774380914222170368 (-46678746325624113/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_2 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4103017366161038777391564669451922297320782269515178669697838574522341875654780768034399763724499465346438016463572298719780146661956547450289446497052878471326952815424498979322995426659621466049214361606256410682869397035619377394105761809694976 (-590715090098360283/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_3 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4194434802158566268449902423814105054758651476964598990232040717611047568172398456679382936436289698383007489409912209910691385708765756473008177680688047947195674481479503632329759633933437046191752102115304029972154437800705391345763301831971072 (-603876536676193043553/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_4 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4190509060755071505271124280064156441477948268794032574589908480217461473790286136418380325093193973951002563152550479791229450659067021884268706542981477435171534520159508826800738630662525459323936941011018493588581688547099162717278978571108611 (-1206622690344232599/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_5 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4189570850286819260609643792838081730309723024633561220677281685862650312977328361860635202068470521856779001530057081900929103576298803272746086711563034657044730916256523068823060546481542596119217354908525093545625602623227213347579908780396681 (-301588139522689629/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_6 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 4177944802466054104061371908765581918484787465070278089086392154844196904702068120941831793760637477864983523245834315464384268843979593799902390117460652473123023296607740704607152068617959680898054613587628663491597634942299708715676949674852609 (-2406009851551141798917/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_7 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 3096993738112910535009812970808124237422043748749815259369312708834254622884985954742961827462389891821316011246965478254924601395620746367271113490882071944075494503778415555650890576388372604627473491588236672556236184458416072189020795498770562 (-59039427737874814167/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_8 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 3157315383694399773409052474969937183042127614963098744806627328668021313636606693154943726179921087343264370567165219303032365171997285165741982954807248014555139095836691784350906048368285135777339338356784819862975498613122898114664824882839680 (-9225070036803356787/1953125000000000000:ℚ) true)
private def leaf_adv350B2Span11_39_9 : ReplayLeaf 51 6 := (decodeReplayLeaf 16 2368024286465744987977736539327411318978934782023570072752220364426098766703237285497095793034174071165423581327530832070770428979411888905966621462565810905633416567819448325122176360222574216302253741344451460728720724109071466764084319518327045 (-297877737788174231397/62500000000000000000:ℚ) true)

private def tree_adv350B2Span11_39 : ChartTree 51 6 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350B2Span11_39_0)
            (.leaf leaf_adv350B2Span11_39_1))
          (.leaf leaf_adv350B2Span11_39_2))
        (.leaf leaf_adv350B2Span11_39_3))
      (.leaf leaf_adv350B2Span11_39_4))
    (.split 2 false
      (.leaf leaf_adv350B2Span11_39_5)
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_39_6)
          (.leaf leaf_adv350B2Span11_39_7))
        (.split 0 true
          (.leaf leaf_adv350B2Span11_39_8)
          (.leaf leaf_adv350B2Span11_39_9))))

private theorem support_adv350B2Span11_39 : ∀ j, ((model_adv350B2Span11_39.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_39_0_valid : leaf_adv350B2Span11_39_0.Valid model_adv350B2Span11_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_39_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_1_valid : leaf_adv350B2Span11_39_1.Valid model_adv350B2Span11_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_39_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_2_valid : leaf_adv350B2Span11_39_2.Valid model_adv350B2Span11_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_39_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_3_valid : leaf_adv350B2Span11_39_3.Valid model_adv350B2Span11_39 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_39_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_4_valid : leaf_adv350B2Span11_39_4.Valid model_adv350B2Span11_39 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) leaf_adv350B2Span11_39_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_5_valid : leaf_adv350B2Span11_39_5.Valid model_adv350B2Span11_39 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) leaf_adv350B2Span11_39_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_6_valid : leaf_adv350B2Span11_39_6.Valid model_adv350B2Span11_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true false) leaf_adv350B2Span11_39_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_7_valid : leaf_adv350B2Span11_39_7.Valid model_adv350B2Span11_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_39_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_8_valid : leaf_adv350B2Span11_39_8.Valid model_adv350B2Span11_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B2Span11_39_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_39_9_valid : leaf_adv350B2Span11_39_9.Valid model_adv350B2Span11_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_adv350B2Span11_39_9 (by decide +kernel)

private theorem valid_adv350B2Span11_39 : tree_adv350B2Span11_39.Valid model_adv350B2Span11_39 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B2Span11_39_0_valid,leaf_adv350B2Span11_39_1_valid⟩,leaf_adv350B2Span11_39_2_valid⟩,leaf_adv350B2Span11_39_3_valid⟩,leaf_adv350B2Span11_39_4_valid⟩,⟨leaf_adv350B2Span11_39_5_valid,⟨⟨leaf_adv350B2Span11_39_6_valid,leaf_adv350B2Span11_39_7_valid⟩,⟨leaf_adv350B2Span11_39_8_valid,leaf_adv350B2Span11_39_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_39 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_39.orders model_adv350B2Span11_39.signs := by
    simpa only [model_adv350B2Span11_39,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_39.orders model_adv350B2Span11_39.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_39.orders model_adv350B2Span11_39.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_39.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_39_0_valid
    · exact cap_adv350B2Span11_36_0_valid
    · exact cap_adv350B2Span11_36_5_valid
    · exact cap_adv350B2Span11_36_6_valid
    · exact cap_adv350B2Span11_36_8_valid
    · exact cap_adv350B2Span11_36_10_valid
  have hExtra : model_adv350B2Span11_39.extra.eval (chartPoint p X)≤model_adv350B2Span11_39.extra.bound := by
    simp only [model_adv350B2Span11_39,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_39.signs i (model_adv350B2Span11_39.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_39 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_39,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_39 valid_adv350B2Span11_39
private def model_adv350B2Span11_40 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 87091225642884667080350561158679453401195797022813404856485050377156102633057761544526823457217828379788773935097181989389428086963619928187889653926231448678083587443159808531580382371425534194937030433883589726595244135577162712524484043290267851400816336015340052849009261689282064470148646079908961500048521152194948364566899565953743455899253863329244810040658935747620433454460776316057815737708725460721520268694293158854324645732660 j.val
  caps := ![cap_adv350B2Span11_36_0,cap_adv350B2Span11_36_7,cap_adv350B2Span11_36_5,cap_adv350B2Span11_36_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_40_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4224872803369574377397368130534044493001110586766072014937557331818630074546994530186736292870228662348450078897400442004579221155162549917342743085451742525379740078786353344994811026193219850555396334289499204107681309149987034845340739162951814 (-608258720882939433057/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_40_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4081116012286930663922693723190233841483545981869011723714957517085171873867302408820778061092216611503600558931145611372812336863843616177729543087862338199439746489152261216869391567278271580465097553248255062127674205197394395158899845719806084 (-117512387739916767/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_40_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3991075000331165027375311457647829019967862008271487841318308037298477530739980901905973610050245084236231389808545102312062884636082135441217812041599787273993997026002804429592594033990919684019229629665749674400969456793894898713258027094847622 (-229839458733390861/50000000000000000:ℚ) true)

private def tree_adv350B2Span11_40 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_40_0)
      (.leaf leaf_adv350B2Span11_40_1))
    (.leaf leaf_adv350B2Span11_40_2)

private theorem support_adv350B2Span11_40 : ∀ j, ((model_adv350B2Span11_40.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_40_0_valid : leaf_adv350B2Span11_40_0.Valid model_adv350B2Span11_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_40_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_40_1_valid : leaf_adv350B2Span11_40_1.Valid model_adv350B2Span11_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_40_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_40_2_valid : leaf_adv350B2Span11_40_2.Valid model_adv350B2Span11_40 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_40) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_40_2 (by decide +kernel)

private theorem valid_adv350B2Span11_40 : tree_adv350B2Span11_40.Valid model_adv350B2Span11_40 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_40_0_valid,leaf_adv350B2Span11_40_1_valid⟩,leaf_adv350B2Span11_40_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_40 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_40.orders model_adv350B2Span11_40.signs := by
    simpa only [model_adv350B2Span11_40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_40.orders model_adv350B2Span11_40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_40.orders model_adv350B2Span11_40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_40.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_36_0_valid
    · exact cap_adv350B2Span11_36_7_valid
    · exact cap_adv350B2Span11_36_5_valid
    · exact cap_adv350B2Span11_36_6_valid
  have hExtra : model_adv350B2Span11_40.extra.eval (chartPoint p X)≤model_adv350B2Span11_40.extra.bound := by
    simp only [model_adv350B2Span11_40,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_40.signs i (model_adv350B2Span11_40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_40 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_40 valid_adv350B2Span11_40
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_36 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_37 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_38 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_39 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_40 p ha hb X h

#print axioms solution
