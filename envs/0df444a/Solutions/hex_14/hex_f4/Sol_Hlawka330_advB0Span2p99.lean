-- Prove2me | solution 1 for Hlawka330.advB0Span2p99
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:15.417833+00:00
-- url     : https://prove2.me/submissions/ad5cfe37-2f75-4cef-956a-fd645a4471e1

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
private def cap_adv330B0Span2p99_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_0_valid : cap_adv330B0Span2p99_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_1_valid : cap_adv330B0Span2p99_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_2_valid : cap_adv330B0Span2p99_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_3_valid : cap_adv330B0Span2p99_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_4_valid : cap_adv330B0Span2p99_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_5_valid : cap_adv330B0Span2p99_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_6_valid : cap_adv330B0Span2p99_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_7_valid : cap_adv330B0Span2p99_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(9738273/25000000:ℚ),(7048643/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_8_valid : cap_adv330B0Span2p99_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p99_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(34712277/100000000:ℚ),(49711611/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p99_0_9_valid : cap_adv330B0Span2p99_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p99_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967480405287/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p99_0 : ChartReplay 64 58 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 18359212725873228510125921472135054652007668330668759735292485702090818341371884399909212193751466519419659839365271024636527526159017954174325824252633122875831549815509345207508143077397690229149222697895529966183007315970955376956844834006494494510234739432356037907265607538639416482583909567202931613038157891122237724655225545209454469794852304417389034757819851623739278485770677793653962454015003347710466918263913484334181921889333629622194884077101876946232410692798313060704838606891450021502929340677701111050882344667587757444251522620307289900814315646594092510370935753770659175424400406382790817998999589098348949390371557413806385948271587209629115907482230254138207288026530991076777963506879293023403721851935589736422709075195074778822436000682767775173054712434498502985880057400841707445565358160872594278382111030340552284451249966735696908850339055202023696067292402059926790680118029318331916131129992254498114515514495791124750206235188601409999039997132161921085509242483234048510784665689040326176230332962404797057312118065965117605445929076407749955968799521782550192545443471900943276818753290230863491524536757176535891223530644551051487727633161074208688091253012567921048507610589492611856078461732247966494816215792421321800730070796679167234171043327646492159466251695785708317363230577167486532315949553159686409204120608743256721752279647282156566817172136798105479887964101167590155571190081227831823741921675210531597010207559757234353327316253495968289470625706 j.val
  caps := ![cap_adv330B0Span2p99_0_0,cap_adv330B0Span2p99_0_1,cap_adv330B0Span2p99_0_2,cap_adv330B0Span2p99_0_3,cap_adv330B0Span2p99_0_4,cap_adv330B0Span2p99_0_5,cap_adv330B0Span2p99_0_6,cap_adv330B0Span2p99_0_7,cap_adv330B0Span2p99_0_8,cap_adv330B0Span2p99_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_0_0 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3195236199445668066197785729386957116736400163833769570969396102963325597300073001036268220881561550419899011650596478507094956287684428367496875253568845407798551023945547403348569674255126678107882638163488986728954731823968982557643528410378373 (-2084921644795345916079/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_1 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2720875736445104974936020692142935984521586765165074884669231145726731149287768705658904044574465310924115888815547142130428919467178471960373801105630332206984897065148264323458324391362022359199360566416252684652607327740465920530361202353463429 (-413928837497375672727/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_2 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2752745902131024888651894973468039754870551860238855598845484109985574370138248579713109021540414770492887101128230020238889401008320573825077097613593513928181276128056344060624836380616528133614740222825426349478259459727810826638325697917657221 (-32352652551142340139/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_3 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2418871933790817968501189937640764622901177300394969669676128445918688064178843996844523350166856635287811625774327061683652396222984731651703415344855089917901047333050642832816350903423397557020131398039458571517783273360627904930761339633176705 (-2060418672951016897767/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_4 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2419156366281470500272537746130623224608813104543607931336378056619936145052840528569243965249806649466785326667632419690177582385923522177896866003632431715581237355246753085561545059830308759720485469683430084747256212202281522185308249075896449 (-16082653193872662591/3906250000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_5 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3556335540480666374649347387070207834585178812320112287257198864650094679557319204171241383596538710500865656003884220315102948595870233748539835839241375626583264509382532778881778306092680654046577866091973484368663316089540727102243429692809346 (-2048035287095250226647/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_6 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3589390086183295657044508953510447241235248784673693895200472073240922839255003508835211014046541480492097281984859582370274648932008657106573608689218491394663037217384805815033285442062865086726051471921503257272096550727882292255916477272105090 (-8268283245978333/2000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_7 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3580122561951916374092765886859150288635729192593587648216547710193530475460880583744650454104372076120472294561970411867321919887510123937538879283566183256061629058118314130131387839584995189913176148612218764229298428997580965141803886613926018 (-2061733844359740669/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_8 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3302978471543836428353635589100791529170492551371051831543887226959079708939432559708188063826612161083503725348451525788212385066699568499205310569331785628431834238472231408801005906095256810497368177146861184214335907080265088699630788240183425 (-520356139187485374057/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_9 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 3592141345404005571181152401822053826871384008728711113210000367877302048041962883623694305355714823027472559192360160431445387993250242420472224412000773753438981590613738726155776107937084570750014900631618953354473643968790534608197004815720578 (-206865526897167253371/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_10 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2268360678510049412592488614680092975676922332463747123937444842151536288187157933551936916449847214441337917736173687388696658587715391605092620198600242866044364475391448768284548262225624945222329565430022141069975350219480547836082904621355137 (-2090801897569716807/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_11 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2263455364111273898081335477250834451937843592297959897948793984181719934601736409927823226966988437087921683628418182312535519314934519725719589872776476460156465666113663410740179728489300431235273006025539728120132560536692509332871557866451073 (-418014853818359511/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_12 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 1295140738168445080724491751869970556765934872098618323686731352690429753820412598969276244232295672165392203161432875104919284234838578572014173501320561331740602119748038631398279840569013371417509964817918144624525774509840840650074315264495875 (-2095690890008073/500000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_13 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2268031471344357495841560852191231213042033002941220653010234662063850978219128224757202167262923308285039919832568790963071444546135516718408335626472393237143830731099976396472869834389331088890193279473441101858275514311779175509127981275832450 (-20835484206100359/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_14 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 1061660837927509915612404154471283531891235702927735556296210344276989489244988715248865112551164633438392483239836385494295780139617433526854537872838792316458291385433444601605162715510357997952606277923728147033566429616970508223424647902322817 (-521240359260120806433/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_15 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 116221226200645849913350130141071472176474130364962639973018637740958915159340844308299784646737541341881150452562415128977724020701592420554715649814818280715517163470940230664913028261908072318616587549282060590196566122128082018589051125219587 (-82161253202503527/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p99_0_16 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 2867490553120178633285469670254772955377854793730864445640590824407221681168984247046732872742534040614264912129393103737522662247624997650219217717717771666979303317019200290775285451314094996554374101100231172226457752731983723629008764557480066 (-816752977557/195312500000:ℚ) true)
private def leaf_adv330B0Span2p99_0_17 : ReplayLeaf 58 10 := (decodeReplayLeaf 16 1216391826326241618326501854443525651325893208933773855076063669912770833288288288054240012011117683318131002681711283401037987192099620202647852655469160938528239223244368332983870486311946902186541093285881073777817576220273558115747188200980740 (-419248778340904579887/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_0 : ChartTree 58 10 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.leaf leaf_adv330B0Span2p99_0_0)
        (.leaf leaf_adv330B0Span2p99_0_1))
      (.split 2 true
        (.leaf leaf_adv330B0Span2p99_0_2)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p99_0_3)
          (.leaf leaf_adv330B0Span2p99_0_4))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p99_0_5)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p99_0_6)
          (.leaf leaf_adv330B0Span2p99_0_7)))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p99_0_8)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p99_0_9)
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv330B0Span2p99_0_10)
              (.leaf leaf_adv330B0Span2p99_0_11))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p99_0_12)
                  (.leaf leaf_adv330B0Span2p99_0_13))
                (.split 1 true
                  (.leaf leaf_adv330B0Span2p99_0_14)
                  (.leaf leaf_adv330B0Span2p99_0_15)))
              (.split 2 true
                (.leaf leaf_adv330B0Span2p99_0_16)
                (.leaf leaf_adv330B0Span2p99_0_17)))))))

private theorem support_adv330B0Span2p99_0 : ∀ j, ((model_adv330B0Span2p99_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_0_0_valid : leaf_adv330B0Span2p99_0_0.Valid model_adv330B0Span2p99_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p99_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_1_valid : leaf_adv330B0Span2p99_0_1.Valid model_adv330B0Span2p99_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p99_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_2_valid : leaf_adv330B0Span2p99_0_2.Valid model_adv330B0Span2p99_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p99_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_3_valid : leaf_adv330B0Span2p99_0_3.Valid model_adv330B0Span2p99_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p99_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_4_valid : leaf_adv330B0Span2p99_0_4.Valid model_adv330B0Span2p99_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p99_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_5_valid : leaf_adv330B0Span2p99_0_5.Valid model_adv330B0Span2p99_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p99_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_6_valid : leaf_adv330B0Span2p99_0_6.Valid model_adv330B0Span2p99_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p99_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_7_valid : leaf_adv330B0Span2p99_0_7.Valid model_adv330B0Span2p99_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p99_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_8_valid : leaf_adv330B0Span2p99_0_8.Valid model_adv330B0Span2p99_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p99_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_9_valid : leaf_adv330B0Span2p99_0_9.Valid model_adv330B0Span2p99_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p99_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_10_valid : leaf_adv330B0Span2p99_0_10.Valid model_adv330B0Span2p99_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p99_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_11_valid : leaf_adv330B0Span2p99_0_11.Valid model_adv330B0Span2p99_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p99_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_12_valid : leaf_adv330B0Span2p99_0_12.Valid model_adv330B0Span2p99_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p99_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_13_valid : leaf_adv330B0Span2p99_0_13.Valid model_adv330B0Span2p99_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p99_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_14_valid : leaf_adv330B0Span2p99_0_14.Valid model_adv330B0Span2p99_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p99_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_15_valid : leaf_adv330B0Span2p99_0_15.Valid model_adv330B0Span2p99_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span2p99_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_16_valid : leaf_adv330B0Span2p99_0_16.Valid model_adv330B0Span2p99_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv330B0Span2p99_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p99_0_17_valid : leaf_adv330B0Span2p99_0_17.Valid model_adv330B0Span2p99_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p99_0_17 (by decide +kernel)

private theorem valid_adv330B0Span2p99_0 : tree_adv330B0Span2p99_0.Valid model_adv330B0Span2p99_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p99_0_0_valid,leaf_adv330B0Span2p99_0_1_valid⟩,⟨leaf_adv330B0Span2p99_0_2_valid,⟨leaf_adv330B0Span2p99_0_3_valid,leaf_adv330B0Span2p99_0_4_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p99_0_5_valid,⟨leaf_adv330B0Span2p99_0_6_valid,leaf_adv330B0Span2p99_0_7_valid⟩⟩,⟨leaf_adv330B0Span2p99_0_8_valid,⟨leaf_adv330B0Span2p99_0_9_valid,⟨⟨leaf_adv330B0Span2p99_0_10_valid,leaf_adv330B0Span2p99_0_11_valid⟩,⟨⟨⟨leaf_adv330B0Span2p99_0_12_valid,leaf_adv330B0Span2p99_0_13_valid⟩,⟨leaf_adv330B0Span2p99_0_14_valid,leaf_adv330B0Span2p99_0_15_valid⟩⟩,⟨leaf_adv330B0Span2p99_0_16_valid,leaf_adv330B0Span2p99_0_17_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p99_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_0.orders model_adv330B0Span2p99_0.signs := by
    simpa only [model_adv330B0Span2p99_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_0.orders model_adv330B0Span2p99_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_0.orders model_adv330B0Span2p99_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p99_0_0_valid
    · exact cap_adv330B0Span2p99_0_1_valid
    · exact cap_adv330B0Span2p99_0_2_valid
    · exact cap_adv330B0Span2p99_0_3_valid
    · exact cap_adv330B0Span2p99_0_4_valid
    · exact cap_adv330B0Span2p99_0_5_valid
    · exact cap_adv330B0Span2p99_0_6_valid
    · exact cap_adv330B0Span2p99_0_7_valid
    · exact cap_adv330B0Span2p99_0_8_valid
    · exact cap_adv330B0Span2p99_0_9_valid
  have hExtra : model_adv330B0Span2p99_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_0.extra.bound := by
    simp only [model_adv330B0Span2p99_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_0.signs i (model_adv330B0Span2p99_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_0 valid_adv330B0Span2p99_0

private def model_adv330B0Span2p99_1 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 140614460370316071798632012804248346885227943685539818473009410021629081476552324353501153499832671341738229904483690338449264551600745248190668009481988231 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3632001329149466711562556749196678043902478289025207103080595403564758205561863070588709467927176663291018403018413574670225768203063847386982553258206117116121610198690124378236255116789121647556641900298753780689783001263043712813448595173281826 (-2091609946676887659/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_1 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p99_1_0

private theorem support_adv330B0Span2p99_1 : ∀ j, ((model_adv330B0Span2p99_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_1_0_valid : leaf_adv330B0Span2p99_1_0.Valid model_adv330B0Span2p99_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p99_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p99_1 : tree_adv330B0Span2p99_1.Valid model_adv330B0Span2p99_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p99_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p99_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_1.orders model_adv330B0Span2p99_1.signs := by
    simpa only [model_adv330B0Span2p99_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_1.orders model_adv330B0Span2p99_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_1.orders model_adv330B0Span2p99_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p99_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_1.extra.bound := by
    simp only [model_adv330B0Span2p99_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_1.signs i (model_adv330B0Span2p99_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_1 valid_adv330B0Span2p99_1

private def model_adv330B0Span2p99_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 710871729150585053967471211986175484388634325199837601949103720219954940112186290754816274497670249568749799002054260935141610061214944053693835396273798771134876098167713537121709934886309993833599715392966673244632987328433889314 (-1843680763320792813/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_2 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p99_2_0

private theorem support_adv330B0Span2p99_2 : ∀ j, ((model_adv330B0Span2p99_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_2_0_valid : leaf_adv330B0Span2p99_2_0.Valid model_adv330B0Span2p99_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p99_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p99_2 : tree_adv330B0Span2p99_2.Valid model_adv330B0Span2p99_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p99_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p99_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_2.orders model_adv330B0Span2p99_2.signs := by
    simpa only [model_adv330B0Span2p99_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_2.orders model_adv330B0Span2p99_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_2.orders model_adv330B0Span2p99_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p99_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_2.extra.bound := by
    simp only [model_adv330B0Span2p99_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_2.signs i (model_adv330B0Span2p99_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_2 valid_adv330B0Span2p99_2

private def model_adv330B0Span2p99_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 712926936079491087036603313698837645738198364740647362888573975361990080933736543391479724452461104345834999874443941364018046962932189043901279986274416430977300364085781838626946077905743023225941659276760851735875143110857003042 (-924505512644835567/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_3 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p99_3_0

private theorem support_adv330B0Span2p99_3 : ∀ j, ((model_adv330B0Span2p99_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_3_0_valid : leaf_adv330B0Span2p99_3_0.Valid model_adv330B0Span2p99_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p99_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p99_3 : tree_adv330B0Span2p99_3.Valid model_adv330B0Span2p99_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p99_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p99_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_3.orders model_adv330B0Span2p99_3.signs := by
    simpa only [model_adv330B0Span2p99_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_3.orders model_adv330B0Span2p99_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_3.orders model_adv330B0Span2p99_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p99_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_3.extra.bound := by
    simp only [model_adv330B0Span2p99_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_3.signs i (model_adv330B0Span2p99_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_3 valid_adv330B0Span2p99_3

private def model_adv330B0Span2p99_4 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1518223854302734711266067627675969356922699684139184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 712431670723047291931141013693535950735254294464835922703227922975549958842978098443723658958943021210560902132161726567694149743075538390350848976318814823717268122329300121175551670156567125637394828762977039644755475265607434274 (-1847726539748691459/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_4 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p99_4_0

private theorem support_adv330B0Span2p99_4 : ∀ j, ((model_adv330B0Span2p99_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_4_0_valid : leaf_adv330B0Span2p99_4_0.Valid model_adv330B0Span2p99_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p99_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p99_4 : tree_adv330B0Span2p99_4.Valid model_adv330B0Span2p99_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p99_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p99_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_4.orders model_adv330B0Span2p99_4.signs := by
    simpa only [model_adv330B0Span2p99_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_4.orders model_adv330B0Span2p99_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_4.orders model_adv330B0Span2p99_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p99_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_4.extra.bound := by
    simp only [model_adv330B0Span2p99_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_4.signs i (model_adv330B0Span2p99_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_4 valid_adv330B0Span2p99_4

private def model_adv330B0Span2p99_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 244794610365967900049126413143566926695424057167709598450356914451273359970480 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p99_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3270403840551855020926247674667797804367079099817686307743182254518339739542889457489553485174917201913092730943939806955026830750380884977568434809120506751480168034270392920370344416148696254518815355671007760365775217089623552704276566436216866 (-1883371930807520229/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p99_5 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p99_5_0

private theorem support_adv330B0Span2p99_5 : ∀ j, ((model_adv330B0Span2p99_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p99_5_0_valid : leaf_adv330B0Span2p99_5_0.Valid model_adv330B0Span2p99_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p99_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p99_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p99_5 : tree_adv330B0Span2p99_5.Valid model_adv330B0Span2p99_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p99_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p99_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p99_5.orders model_adv330B0Span2p99_5.signs := by
    simpa only [model_adv330B0Span2p99_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p99_5.orders model_adv330B0Span2p99_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p99_5.orders model_adv330B0Span2p99_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p99_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p99_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p99_5.extra.bound := by
    simp only [model_adv330B0Span2p99_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p99_5.signs i (model_adv330B0Span2p99_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p99_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p99_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p99_5 valid_adv330B0Span2p99_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p99_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p99_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p99_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p99_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p99_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p99_5 p ha hb X h

#print axioms solution
