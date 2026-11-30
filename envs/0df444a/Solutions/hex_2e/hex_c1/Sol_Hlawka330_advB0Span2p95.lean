-- Prove2me | solution 1 for Hlawka330.advB0Span2p95
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:35:14.885402+00:00
-- url     : https://prove2.me/submissions/8ee30301-0cff-4382-8b38-fe92cb080658

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p95_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_0_valid : cap_adv330B0Span2p95_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_1_valid : cap_adv330B0Span2p95_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_2_valid : cap_adv330B0Span2p95_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_3_valid : cap_adv330B0Span2p95_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_4_valid : cap_adv330B0Span2p95_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_5_valid : cap_adv330B0Span2p95_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p95_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p95_0_6_valid : cap_adv330B0Span2p95_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p95_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p95_0 : ChartReplay 64 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 25342906269416188004700807648930803664979311665683990142141287853427218650789869977592249546710369872508908780894716531159975347037947623803717123383395446796756688421795970061035243164089481535617259510082190124263020081088596170606019532998734188337473807161774976685983819435946665035040899395293741651213246146475029757026369234178063254509305090879111422416282096470648309095469444695055886832058874954467593329477811075479416822766624900559360712138005185448477364506571937291320959491953924583519991369672023846670492908787310951127720225394885638350329650148723379717794942082418021666210647638598195866905059203199228405992912677785374998566906191460686733809522353638074558801453188537423216519971208255668797577593 j.val
  caps := ![cap_adv330B0Span2p95_0_0,cap_adv330B0Span2p95_0_1,cap_adv330B0Span2p95_0_2,cap_adv330B0Span2p95_0_3,cap_adv330B0Span2p95_0_4,cap_adv330B0Span2p95_0_5,cap_adv330B0Span2p95_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p95_0_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 298704933466857509329846322642804352285288744019851401202939558976356046013760445208269386789005364890451014133016870592185293971737407694533894967181247951386861064019901935815976081487618844044471856798414188848732972628515477282067335693099264 (-128952725812636814481/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1924062363575151901310797256679514829759552336922102862080272594637188020565458325514435229166305121433658962932873030375249643673991698789779188602002484155415113547813137660588787343535332904384753666385558173536660912126588867282103353061679234 (-2018494504910434764717/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 719954192664766856845369845320680290498917022016847924804284640283204369093465921843775541935227175389868490170256097275916197649473451080465056068731723184995030972586506110897140544336890245694354394828798129599286674797408277928148685337157890 (-16763772902940729267/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 947150270710654054692966695341299964650703038633870387513177977496844214474939642762474322951132144106051744729932455386234694834977622532915175421137426446389965626720547431012505007850922534983234555420098224300667172830763039272149450995318914 (-1012063895735634532329/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 840639497528057596642035037735590911529009850368134474788655059304171362725828346973945761384083753888715945132786279176742887669907844890424517049641818448561360569343824211145871866093473462688750960240806700378942813419074836169325506755199237 (-2072325010341348421017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_5 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 3301919116797744442341872280859683593834573969623183181479774810151382594246865917116951110517773854188200251726807520326631571104793579440676804801899249588658936853149526648310848659976785922875592857379762233395125900941718476905152392503513350 (-237690132984815468571/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_0_6 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 1570046980420215644148243056288036708765655797912082771965870152707698968557724827934984535774418871951509336523269428768026553640797767478298126969662710685534402641010333814945716969454020025690837348862419619301729563278516998206315509006807174 (-209665250204165786331/50000000000000000000:ℚ) true)

private def tree_adv330B0Span2p95_0 : ChartTree 28 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p95_0_0)
          (.leaf leaf_adv330B0Span2p95_0_1))
        (.leaf leaf_adv330B0Span2p95_0_2))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p95_0_3)
          (.leaf leaf_adv330B0Span2p95_0_4))
        (.leaf leaf_adv330B0Span2p95_0_5)))
    (.leaf leaf_adv330B0Span2p95_0_6)

private theorem support_adv330B0Span2p95_0 : ∀ j, ((model_adv330B0Span2p95_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p95_0_0_valid : leaf_adv330B0Span2p95_0_0.Valid model_adv330B0Span2p95_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p95_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_1_valid : leaf_adv330B0Span2p95_0_1.Valid model_adv330B0Span2p95_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p95_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_2_valid : leaf_adv330B0Span2p95_0_2.Valid model_adv330B0Span2p95_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p95_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_3_valid : leaf_adv330B0Span2p95_0_3.Valid model_adv330B0Span2p95_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p95_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_4_valid : leaf_adv330B0Span2p95_0_4.Valid model_adv330B0Span2p95_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p95_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_5_valid : leaf_adv330B0Span2p95_0_5.Valid model_adv330B0Span2p95_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p95_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_0_6_valid : leaf_adv330B0Span2p95_0_6.Valid model_adv330B0Span2p95_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p95_0_6 (by decide +kernel)

private theorem valid_adv330B0Span2p95_0 : tree_adv330B0Span2p95_0.Valid model_adv330B0Span2p95_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p95_0_0_valid,leaf_adv330B0Span2p95_0_1_valid⟩,leaf_adv330B0Span2p95_0_2_valid⟩,⟨⟨leaf_adv330B0Span2p95_0_3_valid,leaf_adv330B0Span2p95_0_4_valid⟩,leaf_adv330B0Span2p95_0_5_valid⟩⟩,leaf_adv330B0Span2p95_0_6_valid⟩

theorem middlePrimal_replay_adv330B0Span2p95_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p95_0.orders model_adv330B0Span2p95_0.signs := by
    simpa only [model_adv330B0Span2p95_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p95_0.orders model_adv330B0Span2p95_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p95_0.orders model_adv330B0Span2p95_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p95_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p95_0_0_valid
    · exact cap_adv330B0Span2p95_0_1_valid
    · exact cap_adv330B0Span2p95_0_2_valid
    · exact cap_adv330B0Span2p95_0_3_valid
    · exact cap_adv330B0Span2p95_0_4_valid
    · exact cap_adv330B0Span2p95_0_5_valid
    · exact cap_adv330B0Span2p95_0_6_valid
  have hExtra : model_adv330B0Span2p95_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p95_0.extra.bound := by
    simp only [model_adv330B0Span2p95_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p95_0.signs i (model_adv330B0Span2p95_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p95_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p95_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p95_0 valid_adv330B0Span2p95_0
private def model_adv330B0Span2p95_1 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 55319582227205892174313771409855001076055603340427236315981120838224992153388213452171414788500942154897140108760635826513153048185988042372194163758083810502985056490394402209847817273490497672587064739988720460962841418036623628662062786287074199029754097470502889307060309957674127805433714661178486913657702369087129179367473900099814234208970359154438043382736987031610379153412391162042819444950114663447897107757483074583314091579912212429289089509310370050969985523322772993436001376 j.val
  caps := ![cap_adv330B0Span2p95_0_0,cap_adv330B0Span2p95_0_2,cap_adv330B0Span2p95_0_6,cap_adv330B0Span2p95_0_1]
  extra := asRow 0 0

private def leaf_adv330B0Span2p95_1_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 576361419109013610342559750854436190424708215153810081544783976608887792394463685817145017605696990629720249521102638654772605406532054007970383325901863905608067339768852754294706199517834503871570320343314151742145960420334816708693827256484096 (-16384781615031770013/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_1_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3054397185616037233558317716759116064221119793012935996564644638078752016997821428215891908645537036144931350580758428693667775150442668225850631387201347230259060906647683275539785771773614447275515440453275132586539910533447621617601885792174210 (-413396985640616503071/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_1_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 2411401335261374036508081531576915311377959652792352766471338036774482489065013849084534356597853327664395084586876133688829806867173264287023906099097172766773185229799852574538295410436250691151799860758764959431382299463258183208844519697895554 (-410948474271770891439/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_1_3 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 1931613056418584282408378748577644216880105509268690926480159713300896174510270742222127748002788114017070530991439576336334312655049323121730609680082137837965865790733533621968132226735765171487115951755830505244068963744746264553167772123123842 (-1023932983866610924791/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_1_4 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 2210767136427275387054088481816412530649051184293751191520743775121925534847601648003891257548408577093521897536683419007866446401551093885577116103780174912173782774291671208015830032041543671375064971455559864436730776841475485445064897262158082 (-1017398448015213057351/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p95_1 : ChartTree 19 4 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p95_1_0)
          (.leaf leaf_adv330B0Span2p95_1_1))
        (.leaf leaf_adv330B0Span2p95_1_2))
      (.leaf leaf_adv330B0Span2p95_1_3))
    (.leaf leaf_adv330B0Span2p95_1_4)

private theorem support_adv330B0Span2p95_1 : ∀ j, ((model_adv330B0Span2p95_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p95_1_0_valid : leaf_adv330B0Span2p95_1_0.Valid model_adv330B0Span2p95_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p95_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_1_1_valid : leaf_adv330B0Span2p95_1_1.Valid model_adv330B0Span2p95_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p95_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_1_2_valid : leaf_adv330B0Span2p95_1_2.Valid model_adv330B0Span2p95_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p95_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_1_3_valid : leaf_adv330B0Span2p95_1_3.Valid model_adv330B0Span2p95_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p95_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_1_4_valid : leaf_adv330B0Span2p95_1_4.Valid model_adv330B0Span2p95_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p95_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p95_1 : tree_adv330B0Span2p95_1.Valid model_adv330B0Span2p95_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p95_1_0_valid,leaf_adv330B0Span2p95_1_1_valid⟩,leaf_adv330B0Span2p95_1_2_valid⟩,leaf_adv330B0Span2p95_1_3_valid⟩,leaf_adv330B0Span2p95_1_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p95_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p95_1.orders model_adv330B0Span2p95_1.signs := by
    simpa only [model_adv330B0Span2p95_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p95_1.orders model_adv330B0Span2p95_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p95_1.orders model_adv330B0Span2p95_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p95_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p95_0_0_valid
    · exact cap_adv330B0Span2p95_0_2_valid
    · exact cap_adv330B0Span2p95_0_6_valid
    · exact cap_adv330B0Span2p95_0_1_valid
  have hExtra : model_adv330B0Span2p95_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p95_1.extra.bound := by
    simp only [model_adv330B0Span2p95_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p95_1.signs i (model_adv330B0Span2p95_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p95_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p95_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p95_1 valid_adv330B0Span2p95_1
private def model_adv330B0Span2p95_2 : ChartReplay 64 15 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 7950643062191850709065380454782111173703151250453981306394969360626217936607798326195411235870014288429138673047916377663169031300343068823077855046940006990208310224582046754725805086568123816540782963971935922708744795711098541279020398935920980997363610321354573221018703643388450046268566262603577847170139711399914556071702741925918370302176306079762895504390631788841981321772092568 j.val
  caps := ![cap_adv330B0Span2p95_0_0,cap_adv330B0Span2p95_0_1,cap_adv330B0Span2p95_0_2,cap_adv330B0Span2p95_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p95_2_0 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3583166875197565001936069468823117408738857013150173820487820168616132220793383929492169133209817941634069402442034653658089575443964508181392429801714402830326826762728782112502044459548871023110730957316970232015865259350337062381225914911809666 (-523164703557979247277/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_2_1 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3568632036315112683575861807605303779575971035687579015374281496679610882117286914536954241488673079734651416068115249790023432814310170984175564300493823216539162001995234121993329250257867729214076513749536875500368926931541674164191707941929090 (-513779155368591699/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_2_2 : ReplayLeaf 15 4 := (decodeReplayLeaf 16 3531479839461891671120285465279882666849817672884072097954490380295833811615966567711758362104844790176065024985966721297211662719145634257372054116842960957481535430007124109649384897159261518630262725352134225675712824648619100136379269831201027 (-2033721304263886613307/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p95_2 : ChartTree 15 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv330B0Span2p95_2_0)
      (.leaf leaf_adv330B0Span2p95_2_1))
    (.leaf leaf_adv330B0Span2p95_2_2)

private theorem support_adv330B0Span2p95_2 : ∀ j, ((model_adv330B0Span2p95_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p95_2_0_valid : leaf_adv330B0Span2p95_2_0.Valid model_adv330B0Span2p95_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p95_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_2_1_valid : leaf_adv330B0Span2p95_2_1.Valid model_adv330B0Span2p95_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p95_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_2_2_valid : leaf_adv330B0Span2p95_2_2.Valid model_adv330B0Span2p95_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p95_2_2 (by decide +kernel)

private theorem valid_adv330B0Span2p95_2 : tree_adv330B0Span2p95_2.Valid model_adv330B0Span2p95_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p95_2_0_valid,leaf_adv330B0Span2p95_2_1_valid⟩,leaf_adv330B0Span2p95_2_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p95_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p95_2.orders model_adv330B0Span2p95_2.signs := by
    simpa only [model_adv330B0Span2p95_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p95_2.orders model_adv330B0Span2p95_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p95_2.orders model_adv330B0Span2p95_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p95_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p95_0_0_valid
    · exact cap_adv330B0Span2p95_0_1_valid
    · exact cap_adv330B0Span2p95_0_2_valid
    · exact cap_adv330B0Span2p95_0_6_valid
  have hExtra : model_adv330B0Span2p95_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p95_2.extra.bound := by
    simp only [model_adv330B0Span2p95_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p95_2.signs i (model_adv330B0Span2p95_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p95_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p95_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p95_2 valid_adv330B0Span2p95_2
private def model_adv330B0Span2p95_3 : ChartReplay 64 20 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 22981823066889504663418966349202049199609805976689140757560553265284598870036028414746960634718881469795053737996251381092699658128636105021761143980541581862059562417227770912620499026454948774885208352680647992247997852048926521066391804589223739806577087253939966927825467245344628216679144556006160669256027559956178753535551265988983148169507204886154970837837983718560345371081737963921676986487734434138417503113114740586636910357674934546971543649893115879517570023398123707452874620936255451515154281371126912 j.val
  caps := ![cap_adv330B0Span2p95_0_0,cap_adv330B0Span2p95_0_2,cap_adv330B0Span2p95_0_6,cap_adv330B0Span2p95_0_1]
  extra := asRow 0 0

private def leaf_adv330B0Span2p95_3_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 575545420842790075333672037616302221709656793898978625200626513942912027271110875909303243687293312994902221387185725152745993025178332575909678575022424642860284540764000388335927413077203031954539659801798134773365818615167347916666547800633474 (-1023083850808114137111/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_3_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2935548892682073382551364853519274692782582181810588239805185399063870244461447040843756028782951520939423304897221001296815612890692654773445760620371827268867796167225046870460603416149445248383360984746651731095649179059041838022153100213592194 (-1020551673861715089483/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_3_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2564398275250517731420646213984316127676635492116819353074679363610144362492219678189293855451744760762067795052045937898821452430045726362552036132464469792429186863948617774109275766924997080598947092831873283904597696426145039560232806516600962 (-2021480558991556320177/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_3_3 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 1891220699442678952176382005691669809202883232561359094669150943688659996434008758013194183741924558246602210731619552044759511678126791814370164307530103951444803856046446923307825669079594514149698464378892893473980238746797331443460147102662786 (-2067213384391983702609/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_3_4 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2405791138805635449201968843507457250138024639607591314026307051449006528564417354510414511974405831984769917620403662650200220667542560873578347232054438639547323510355687773275335650588981041313760303709002625118195509185767360289171421803151618 (-2051852979456031269723/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p95_3 : ChartTree 20 4 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p95_3_0)
          (.leaf leaf_adv330B0Span2p95_3_1))
        (.leaf leaf_adv330B0Span2p95_3_2))
      (.leaf leaf_adv330B0Span2p95_3_3))
    (.leaf leaf_adv330B0Span2p95_3_4)

private theorem support_adv330B0Span2p95_3 : ∀ j, ((model_adv330B0Span2p95_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p95_3_0_valid : leaf_adv330B0Span2p95_3_0.Valid model_adv330B0Span2p95_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p95_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_3_1_valid : leaf_adv330B0Span2p95_3_1.Valid model_adv330B0Span2p95_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p95_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_3_2_valid : leaf_adv330B0Span2p95_3_2.Valid model_adv330B0Span2p95_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p95_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_3_3_valid : leaf_adv330B0Span2p95_3_3.Valid model_adv330B0Span2p95_3 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p95_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_3_4_valid : leaf_adv330B0Span2p95_3_4.Valid model_adv330B0Span2p95_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p95_3_4 (by decide +kernel)

private theorem valid_adv330B0Span2p95_3 : tree_adv330B0Span2p95_3.Valid model_adv330B0Span2p95_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p95_3_0_valid,leaf_adv330B0Span2p95_3_1_valid⟩,leaf_adv330B0Span2p95_3_2_valid⟩,leaf_adv330B0Span2p95_3_3_valid⟩,leaf_adv330B0Span2p95_3_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p95_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p95_3.orders model_adv330B0Span2p95_3.signs := by
    simpa only [model_adv330B0Span2p95_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p95_3.orders model_adv330B0Span2p95_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p95_3.orders model_adv330B0Span2p95_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p95_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p95_0_0_valid
    · exact cap_adv330B0Span2p95_0_2_valid
    · exact cap_adv330B0Span2p95_0_6_valid
    · exact cap_adv330B0Span2p95_0_1_valid
  have hExtra : model_adv330B0Span2p95_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p95_3.extra.bound := by
    simp only [model_adv330B0Span2p95_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p95_3.signs i (model_adv330B0Span2p95_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p95_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p95_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p95_3 valid_adv330B0Span2p95_3
private def model_adv330B0Span2p95_4 : ChartReplay 64 11 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 323999174957604785278538657120479276219379447479617262243704913864000134232992659774600188238778091788815926673988338677000348392118456555391504495053031662189822878471230545661648587050028417622407680236528408604769524275069970089996163532635057323140436638429073071931319757302474327 j.val
  caps := ![cap_adv330B0Span2p95_0_0,cap_adv330B0Span2p95_0_2,cap_adv330B0Span2p95_0_1,cap_adv330B0Span2p95_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p95_4_0 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3539992679903511824312718556889223234662143561259584644643580337552323369509036571425472828189754082274155700751180084003657713673597021588251199790351296117646221383130402967438403650200056520070280089119216199442813821690379707824317650871812226 (-130159248635478723591/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_4_1 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3248333233717650764356737195213286009881270863038884656098234414830028937189234997543417803886508063163660780724006312938655960949118049240301796150966042512661130334819096594522206975327687617211598879305116983965039434053463939938250610996203650 (-500890370074325569731/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p95_4_2 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3409364844582169300637634531542681509460088210732061114048059087207472775073424233529700331478944967096942176143467907907583343299022210812850373075723804089424114712391721258649762693004779703138411392550163516806288146090065030208706015524528387 (-61356165893077315551/15625000000000000000:ℚ) true)

private def tree_adv330B0Span2p95_4 : ChartTree 11 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv330B0Span2p95_4_0)
      (.leaf leaf_adv330B0Span2p95_4_1))
    (.leaf leaf_adv330B0Span2p95_4_2)

private theorem support_adv330B0Span2p95_4 : ∀ j, ((model_adv330B0Span2p95_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p95_4_0_valid : leaf_adv330B0Span2p95_4_0.Valid model_adv330B0Span2p95_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p95_4_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_4_1_valid : leaf_adv330B0Span2p95_4_1.Valid model_adv330B0Span2p95_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p95_4_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p95_4_2_valid : leaf_adv330B0Span2p95_4_2.Valid model_adv330B0Span2p95_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p95_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p95_4_2 (by decide +kernel)

private theorem valid_adv330B0Span2p95_4 : tree_adv330B0Span2p95_4.Valid model_adv330B0Span2p95_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p95_4_0_valid,leaf_adv330B0Span2p95_4_1_valid⟩,leaf_adv330B0Span2p95_4_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p95_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p95_4.orders model_adv330B0Span2p95_4.signs := by
    simpa only [model_adv330B0Span2p95_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p95_4.orders model_adv330B0Span2p95_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p95_4.orders model_adv330B0Span2p95_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p95_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p95_0_0_valid
    · exact cap_adv330B0Span2p95_0_2_valid
    · exact cap_adv330B0Span2p95_0_1_valid
    · exact cap_adv330B0Span2p95_0_6_valid
  have hExtra : model_adv330B0Span2p95_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p95_4.extra.bound := by
    simp only [model_adv330B0Span2p95_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p95_4.signs i (model_adv330B0Span2p95_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p95_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p95_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p95_4 valid_adv330B0Span2p95_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p95_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p95_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p95_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p95_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p95_4 p ha hb X h

#print axioms solution
