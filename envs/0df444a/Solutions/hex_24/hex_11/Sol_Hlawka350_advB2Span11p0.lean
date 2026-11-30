-- Prove2me | solution 1 for Hlawka350.advB2Span11p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:35.601538+00:00
-- url     : https://prove2.me/submissions/7dee8421-c6c1-48af-b6d9-10cd6e872954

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
private def cap_adv350B2Span11_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_0_valid : cap_adv350B2Span11_0_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_1_valid : cap_adv350B2Span11_0_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_2_valid : cap_adv350B2Span11_0_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_3_valid : cap_adv350B2Span11_0_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_4_valid : cap_adv350B2Span11_0_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_5_valid : cap_adv350B2Span11_0_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_6_valid : cap_adv350B2Span11_0_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_0_7_valid : cap_adv350B2Span11_0_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_0_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_0 : ChartReplay 64 55 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 20779154928138911485299322518489385396888534327329884108338439353299085559430386436417604708811277740489565145754898236110933450556672499750301643571664264829520731134544646264042818917106092848271594134614876261773787459521035854292960929010896397019930565419386029305224933983922605735030934905168967615526129001311643605524882319070342787972726593690433975694050663944468378231357434839265393147990752700548518909498696059432068611084880415801424206835328523196322273491461458306601023280337404588235383739140143353930342726841184459917434349683668825317112049120380611446768982626980804108263699398040633786902176463063576659861089121086831889771839273527135064635949353539976547753435003908985154517268059914803493303614907518049516500552186253689128695197944114966457991934961100109211421051115162398764724724804429562800641883376178670692660893825127141790842681132322727185579405460236774973532222490009209293222322763251106681594729925180851054390942976733211012541205703522306793471212495765879382013096558430064424496546476092997078558730245421557359884808886072617222247529895107555698985362502476483108071883151804430825489335878238065540778925737228666215202423199466999534370256069853964473276853429331374952589638766653428814593319781189532591704281543884259581657744167247565244300282928120018792555544713895472848998185982395254317800331177459861438025301717428127692646084806764137055312377652435167538886 j.val
  caps := ![cap_adv350B2Span11_0_0,cap_adv350B2Span11_0_1,cap_adv350B2Span11_0_2,cap_adv350B2Span11_0_3,cap_adv350B2Span11_0_4,cap_adv350B2Span11_0_5,cap_adv350B2Span11_0_6,cap_adv350B2Span11_0_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_0_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 424415108143950535123464138221276254011861665270668950289125016913407886136963752108935056589864870515892761357120125027391563034772467444646330990756422150384677199520763340008272367252394344035928542384296365241617705666706292290880282437849344 (-24059876305587477/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 684605407199394104011622435789290593794178859384705060354350708200161634732045591278083656390372818946346059419256695732119146760494937145013467040266320222956240824020645974499393765808771515714585124920237398712645388182395192045855621415977216 (-147897899467153512639/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1554574998993697877050323648754684188252743004698642186084350809306822904711950658602305916953776607517827990779608892652116850222655108320970771325885222456853101075153796592040517946246415035732291620294069593888625973402157154453334442177855748 (-607918836077272623999/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 617606240055072773341024131389706837357023522733639907652693599004003602692914607169243713110689133267263296659622158970099377003704720420204504907762355422607569953734196812885843014132117490759798964090385698323800368638649893857736884450439302 (-152020864755827552373/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 571412293771660068260706033815798495014015415510668415694930114580454189162827790952816136983048875714506635329191804877572389524335459475728781731099727054137152966705221061096370005937736901851848034158257533158659960033458222114490195984339077 (-592391398447497288519/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 466708161796403091608959416350695603978708369116854337746547066742158246815486485784118547655025112330386397561152954495371087532301730339602964440452612200022566596166275820137248482743990504225514224767167375938594245045847829690322670339207681 (-1208644138949021965533/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 526723234995567784340635779640635019564710816944799820386915133790683290966248556401660578620660393699226106677260444936784356907927383663704335115917685944978630820621729955037129226209452623667468359736460023815001505739114279018184653113520261 (-94929752871047496351/20000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 558411749382054420302118129194844961289570153070259338532895023410966458465006037418136051708230269585161972557456153370375064746731419650862113063046748506001344386560136646350667360476521026122196822664111941615732186391914947574842310169506309 (-2431860208770188916813/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 2506033561670422470103724516876100265229901743333980504744383429373903671484066111703239864410473880579552483374743755776147644052277087238356915672475407715551855426920750619742088681447404093255142032279579299722999462689874318544574179324514434 (-597008711928107289/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 2364269725495268589307552191344614024135033857558310049540278213036181013256763839696884101186126319290446156019303280613454638531181103833037075382402719831519076382644539442971097005221826077949484564245835111430962404038608458370382552415133959 (-1188282708457554480471/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_10 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 730705350107461972745739932495578313337650196651284044713898807689017304639198122678700852963057755958040002133332757015509402182736993289293915699119477156936300215705024086380948692634536407493261223640320786790756582756184162353071373422162437 (-3000390330364761/625000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_11 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 651277108247977677136612841464371545112835874408840570784701055282000689888454131675359361932895451337135829388597609557775305677173066253936179274370604018265226975033054760553004113088754618470994780599433927419126712408194070303349905674969605 (-1201891697521755479433/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_12 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 617704463033300706161718812721156372816156953297056429388676737975335363055303559219902929132489318405538120669132016317845954449126806108361140565109461419953273826731491852439958616382768859050338900654306684979994543870673976970212386250916358 (-1211211862023857213331/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_0_13 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 501758423381247699976318588742056409667195939689413426549891573552365432092301222922078113254716145047815505695262864355828398464511332034220102668121061091497363719126046776560459140182272885614546515803265643453287682112171994914318143106081286 (-1208988012400283815353/250000000000000000000:ℚ) true)

private def tree_adv350B2Span11_0 : ChartTree 55 8 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_0_0)
          (.leaf leaf_adv350B2Span11_0_1))
        (.leaf leaf_adv350B2Span11_0_2))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_0_3)
          (.leaf leaf_adv350B2Span11_0_4))
        (.split 1 true
          (.leaf leaf_adv350B2Span11_0_5)
          (.leaf leaf_adv350B2Span11_0_6))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B2Span11_0_7)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_0_8)
          (.leaf leaf_adv350B2Span11_0_9)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B2Span11_0_10)
          (.leaf leaf_adv350B2Span11_0_11))
        (.split 2 true
          (.leaf leaf_adv350B2Span11_0_12)
          (.leaf leaf_adv350B2Span11_0_13))))

private theorem support_adv350B2Span11_0 : ∀ j, ((model_adv350B2Span11_0.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_0_0_valid : leaf_adv350B2Span11_0_0.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B2Span11_0_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_1_valid : leaf_adv350B2Span11_0_1.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_0_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_2_valid : leaf_adv350B2Span11_0_2.Valid model_adv350B2Span11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B2Span11_0_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_3_valid : leaf_adv350B2Span11_0_3.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B2Span11_0_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_4_valid : leaf_adv350B2Span11_0_4.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_0_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_5_valid : leaf_adv350B2Span11_0_5.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_0_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_6_valid : leaf_adv350B2Span11_0_6.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_0_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_7_valid : leaf_adv350B2Span11_0_7.Valid model_adv350B2Span11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B2Span11_0_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_8_valid : leaf_adv350B2Span11_0_8.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_0_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_9_valid : leaf_adv350B2Span11_0_9.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_0_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_10_valid : leaf_adv350B2Span11_0_10.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350B2Span11_0_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_11_valid : leaf_adv350B2Span11_0_11.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_0_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_12_valid : leaf_adv350B2Span11_0_12.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_0_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_0_13_valid : leaf_adv350B2Span11_0_13.Valid model_adv350B2Span11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_0_13 (by decide +kernel)

private theorem valid_adv350B2Span11_0 : tree_adv350B2Span11_0.Valid model_adv350B2Span11_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_0_0_valid,leaf_adv350B2Span11_0_1_valid⟩,leaf_adv350B2Span11_0_2_valid⟩,⟨⟨leaf_adv350B2Span11_0_3_valid,leaf_adv350B2Span11_0_4_valid⟩,⟨leaf_adv350B2Span11_0_5_valid,leaf_adv350B2Span11_0_6_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_0_7_valid,⟨leaf_adv350B2Span11_0_8_valid,leaf_adv350B2Span11_0_9_valid⟩⟩,⟨⟨leaf_adv350B2Span11_0_10_valid,leaf_adv350B2Span11_0_11_valid⟩,⟨leaf_adv350B2Span11_0_12_valid,leaf_adv350B2Span11_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_0 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_0.orders model_adv350B2Span11_0.signs := by
    simpa only [model_adv350B2Span11_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_0.orders model_adv350B2Span11_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_0.orders model_adv350B2Span11_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_0.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_0_0_valid
    · exact cap_adv350B2Span11_0_1_valid
    · exact cap_adv350B2Span11_0_2_valid
    · exact cap_adv350B2Span11_0_3_valid
    · exact cap_adv350B2Span11_0_4_valid
    · exact cap_adv350B2Span11_0_5_valid
    · exact cap_adv350B2Span11_0_6_valid
    · exact cap_adv350B2Span11_0_7_valid
  have hExtra : model_adv350B2Span11_0.extra.eval (chartPoint p X)≤model_adv350B2Span11_0.extra.bound := by
    simp only [model_adv350B2Span11_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_0.signs i (model_adv350B2Span11_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_0 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_0 valid_adv350B2Span11_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_0 p ha hb X h

#print axioms solution
