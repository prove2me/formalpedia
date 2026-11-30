-- Prove2me | solution 1 for Hlawka330.advB0Span2p34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:00:26.829902+00:00
-- url     : https://prove2.me/submissions/d3c1e814-9b17-4bb5-b692-6391c189928e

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
private def cap_adv330B0Span2p34_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_0_valid : cap_adv330B0Span2p34_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_1_valid : cap_adv330B0Span2p34_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_2_valid : cap_adv330B0Span2p34_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_3_valid : cap_adv330B0Span2p34_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_4_valid : cap_adv330B0Span2p34_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_5_valid : cap_adv330B0Span2p34_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1761571684321/2000000000000:ℚ),(5958049/20000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_6_valid : cap_adv330B0Span2p34_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3578257317303/5000000000000:ℚ),(25904081/50000000:ℚ),(4778831/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_7_valid : cap_adv330B0Span2p34_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_8_valid : cap_adv330B0Span2p34_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_9_valid : cap_adv330B0Span2p34_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p34_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p34_0_10_valid : cap_adv330B0Span2p34_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p34_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p34_0 : ChartReplay 64 102 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1875361940671290721046089942766807541775139524464458692978555727689656538003148368433663907373531546188443970038665843576270782643988998869255276616084600154072093903530473362049119286912317344876797823923679359228935085674675029061134097129402621152276337812624550557497069764585251307468148198955423302130572229443049537359119267213274128804687306299288805105071474543655121927170498010617720471838775930950812812412278981767027769581384991867121793514390640617579080480588764524588729061451266427821073475717506058538504706945753697554833497241290409220426631377877839947272292918980788589429539642745779238170729590811463917780913220743713268335785971302650342436466686015736211433306205379476644055497832074504873320737172047737546022427909150711232303248314981483382238560672602712844928040263075706879988256423389609055491935966094765153359521500461195189871093790760701043066553660330958964075637417900341800069955783815546312610824680254575867193721937786974918260185035344161136734448081882538179111623990916345048773837684973558235669633665320329204241514964109934660034569165820653065090235974023772530616560007593557968794284529388870680744291339200186556923872042685609422852183106541707298624435496638645830120274864471466059989153784432098363692047246337129973385142058141739480683889591186459694395126967204089436551834462486158615013847084943814150272244942508315752328243371915761701098174978289851216534483629587682972956386187029750706944568467032618553844047549060298344081793053351393462932664287831940286489709480660563339780483333853244708745180841285470768894936302104853401905969917581409472805159373222121698871003483721922575884456210868215111746345500359421171860407217678985616068931414090780818521556898403522795719114482911026277329043593345225640368913691560251750889418658840775493578815466425436732391081125054669116707461876364817165600204985460711131841448515042964321630548976339732466324916403629671941217264253767873332081063053656197762807078264426173564432625866823960642327014995501754812505369663685236357656143856221058469167577185714561862149419878543278688950042126000367878984194502464072651880354369585872311351780117831472125656352189125221317481480052139734943141488502538764605156687317336798150608177406033952769106098664190318432770087444424897549898760959591638587304099164208216388453624083349822920718218545179232673098394155921105102383607082783068847628935908769629553338563200312841030330906180892360035973100789992518664632958785880222105923226651500424360951234355142491708394343983250350364645407381680707769985728612330620150609002897296138458498035450092578880552885113459727 j.val
  caps := ![cap_adv330B0Span2p34_0_0,cap_adv330B0Span2p34_0_1,cap_adv330B0Span2p34_0_2,cap_adv330B0Span2p34_0_3,cap_adv330B0Span2p34_0_4,cap_adv330B0Span2p34_0_5,cap_adv330B0Span2p34_0_6,cap_adv330B0Span2p34_0_7,cap_adv330B0Span2p34_0_8,cap_adv330B0Span2p34_0_9,cap_adv330B0Span2p34_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p34_0_0 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 180554802481561283414377654259409273676080172110121512187354270348325967717240650578730711335810378271619596595139600904122677335665893613875082027885959266104098335697369348410088224911711301588108306249268763173535096770926480401668382042812672 (-522054822411750642933/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_1 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 2691888601405738653654836470091859955066525586739792388206162111712620947584787549269730475278153979888995449549154664949455750208398269068480851917177746067197082259840078930395559943626534981095104044893448427065765883769446442263268604036071680 (-8168065546825190397/1953125000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_2 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1268572216989154780862629900725499566024311168190608895753017520805673434008435201087175915400046319057454759005050693117145218259916328660168203003806592408122004366790413397419180590136413389588470353656715654610488740593222328229559717473775872 (-209716292192734224621/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_3 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1428998106464467904968750037263660105650869858013310430565253212027405190844629368060901744129605620111846332340579273356749410025763904448851669995352939084565096193700584405992940246474328558303542196172116297689621033629355598944525082182332545 (-8193588112838220501/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_4 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 2668124917985004179193534148946086727358226952070795435523286451852000000513125505019067976660444963596426980952205788201997890611625411277594013931083240670648493702781817682392740953744076925150156824745887141320190564624866724024828623888765058 (-1039687909051331325003/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_5 : ReplayLeaf 102 11 := (decodeReplayLeaf 15 7981821407405102020295801755821374374525354369604088780530137427369914225738584797815911878088125825990778507938969650753486238651425901504806572297473787947140114388215503411381148025827777871588892202837530887516509003333193988 (-1048132084002968407887/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_6 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 278637491937243062707946104517327163317359560147211538855863410608486400287441140377344604063174566243529728314043077269224885565002483200838592983652639952927005723138826045861200084922905862147370240955171718509082419696907838007758441631351045 (-524275683205623407283/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_7 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 218837149640362161396426738229546223250391850263600930255625152548803987125734376113421356883447970653221562960379281194002174264453781225191028869811533432581745609111218382116198814147958454063379194994597156288852014610591847131340106582691970 (-524313821402066205903/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_8 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 567884757855077837666242952252337984534178401533585207372501084661341098838365188033858543439559495538496154833106089518398455817408055492587139330359627259595167080855680290279654875270785298337813044438255712559924921560826960131132849457549442 (-41398196397679851/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_9 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 897879608798957610214381885044818200501016963489261766797426459532713759890554623389506630810922925179388491229562187771345541081704682474672378448549141049260810296018431818281065995644160564346681766222697073558062158741110415406012414396846342 (-104383439877137142549/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_10 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1768396446621522496496949267924355050818900252094757300572634105601499201840990167219192929905548956790072835238750002859928345950171923625847020647784057410593881361225593725335725655192839041970032638209845796083741607701316940090991062766747911 (-2059567357652986929/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_11 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 416627414271905953355943977320063399625206062175224553539654002770637653834370373938635228417460872153527464904555633161229829925302782165257947781529108589965451831065985998104185126375534184805038597801651416111608043696301057653819455431672066 (-16636121527824432717/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_12 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 2098450814803602873050887875831413247496749406940199080779904976851909827608998719381379927875985206426714043431346103570478335804327335074423376843502911316919994239934239031030027667951771800137912952511031150061882469066872768206051753621381250 (-20791859738918331/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_13 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 871949758377066994287801965766090573609890983074979586262522928622489281946141332975261565504420627852039496725948921410465826204321905906798583293834445104560084785591847439794226562893742702642442255879374516323062476160833265560757349553692802 (-25692389843692512753/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_14 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 947322571161722798919378137801272917605575503320076954878942095229941355646616541051098639428228967311792728986617311571219261321668448163884866911413590291208827325536489615781422424408637017960262700154318806712255128849569453335132922320077065 (-209442842405644476471/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_15 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 2379140439557846594683723592775664810424242147285208774816447323953467728063542348474097357441608675979932390213244788354976693544469849871410144275758287336313840889804295582922672360796004356667431819072069608427964205153171474226766866817532034 (-503897355070842504879/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_16 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 449971575804531547986940442143725233185328109968975182410717805217131113374306524786676300126583197949990215500459435476265392155509124175621559489704971463022936395726905736559922255240187746783106410616267536062707432338794831071146392024670338 (-2089954834291590943821/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_17 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1695156512859721670275202066686058358809017836948150973081796392126994295248617362989277246160634325031152839072546647337361928836641014283157382453132633241338912228080097066088486712277862999748799634239894780581129612534155143203890253904380034 (-82863041616680577723/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_18 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 854272617693119936640761309329033268474307424615032280226051114020357092670979845185178970878840580202069617441346886181102546736168679882280529082943699896014935864045900059020175426425745116414652901972560792491344975197830861043508773092851842 (-415662827418975360813/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_19 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 520245415255612955001022596125496233295783262044663963986987425533781814701831379674992337056490297975760646241883616464140811144460888795460641701567644883251592814275863536418602384842135453728488187671755446993390140494227280314186781564891266 (-209589735958494093141/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_20 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 1682185323361779343658782577536330948993635942468825143976635543577102740557205934437585336491200269425075628860232550243689161626343063165163193628677780786755094022074920784614039203032661211456036270386856784388990063950318301380090476766032002 (-1039005509276097378117/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p34_0_21 : ReplayLeaf 102 11 := (decodeReplayLeaf 16 997689965166039782722719297923120967214397737398126068858037111912652944322050630196563506846020048368617091592611359704573485558100351216412207818708058738320779515331283796696781306000330837545406538255087286312996828767493140604786160284811394 (-522664866722704290783/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p34_0 : ChartTree 102 11 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p34_0_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p34_0_1)
              (.leaf leaf_adv330B0Span2p34_0_2))
            (.leaf leaf_adv330B0Span2p34_0_3)))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p34_0_4)
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.leaf leaf_adv330B0Span2p34_0_5)
                  (.leaf leaf_adv330B0Span2p34_0_6))
                (.split 0 true
                  (.leaf leaf_adv330B0Span2p34_0_7)
                  (.leaf leaf_adv330B0Span2p34_0_8)))
              (.split 0 false
                (.leaf leaf_adv330B0Span2p34_0_9)
                (.leaf leaf_adv330B0Span2p34_0_10)))
            (.leaf leaf_adv330B0Span2p34_0_11))))
      (.split 1 false
        (.leaf leaf_adv330B0Span2p34_0_12)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p34_0_13)
            (.leaf leaf_adv330B0Span2p34_0_14))
          (.leaf leaf_adv330B0Span2p34_0_15))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p34_0_16)
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv330B0Span2p34_0_17)
              (.leaf leaf_adv330B0Span2p34_0_18))
            (.leaf leaf_adv330B0Span2p34_0_19))
          (.leaf leaf_adv330B0Span2p34_0_20)))
      (.leaf leaf_adv330B0Span2p34_0_21))

private theorem support_adv330B0Span2p34_0 : ∀ j, ((model_adv330B0Span2p34_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p34_0_0_valid : leaf_adv330B0Span2p34_0_0.Valid model_adv330B0Span2p34_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p34_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_1_valid : leaf_adv330B0Span2p34_0_1.Valid model_adv330B0Span2p34_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p34_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_2_valid : leaf_adv330B0Span2p34_0_2.Valid model_adv330B0Span2p34_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p34_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_3_valid : leaf_adv330B0Span2p34_0_3.Valid model_adv330B0Span2p34_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p34_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_4_valid : leaf_adv330B0Span2p34_0_4.Valid model_adv330B0Span2p34_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p34_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_5_valid : leaf_adv330B0Span2p34_0_5.Valid model_adv330B0Span2p34_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_adv330B0Span2p34_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_6_valid : leaf_adv330B0Span2p34_0_6.Valid model_adv330B0Span2p34_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p34_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_7_valid : leaf_adv330B0Span2p34_0_7.Valid model_adv330B0Span2p34_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_adv330B0Span2p34_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_8_valid : leaf_adv330B0Span2p34_0_8.Valid model_adv330B0Span2p34_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p34_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_9_valid : leaf_adv330B0Span2p34_0_9.Valid model_adv330B0Span2p34_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p34_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_10_valid : leaf_adv330B0Span2p34_0_10.Valid model_adv330B0Span2p34_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv330B0Span2p34_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_11_valid : leaf_adv330B0Span2p34_0_11.Valid model_adv330B0Span2p34_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p34_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_12_valid : leaf_adv330B0Span2p34_0_12.Valid model_adv330B0Span2p34_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p34_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_13_valid : leaf_adv330B0Span2p34_0_13.Valid model_adv330B0Span2p34_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p34_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_14_valid : leaf_adv330B0Span2p34_0_14.Valid model_adv330B0Span2p34_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p34_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_15_valid : leaf_adv330B0Span2p34_0_15.Valid model_adv330B0Span2p34_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p34_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_16_valid : leaf_adv330B0Span2p34_0_16.Valid model_adv330B0Span2p34_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p34_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_17_valid : leaf_adv330B0Span2p34_0_17.Valid model_adv330B0Span2p34_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv330B0Span2p34_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_18_valid : leaf_adv330B0Span2p34_0_18.Valid model_adv330B0Span2p34_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p34_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_19_valid : leaf_adv330B0Span2p34_0_19.Valid model_adv330B0Span2p34_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p34_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_20_valid : leaf_adv330B0Span2p34_0_20.Valid model_adv330B0Span2p34_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p34_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p34_0_21_valid : leaf_adv330B0Span2p34_0_21.Valid model_adv330B0Span2p34_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p34_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p34_0_21 (by decide +kernel)

private theorem valid_adv330B0Span2p34_0 : tree_adv330B0Span2p34_0.Valid model_adv330B0Span2p34_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p34_0_0_valid,⟨⟨leaf_adv330B0Span2p34_0_1_valid,leaf_adv330B0Span2p34_0_2_valid⟩,leaf_adv330B0Span2p34_0_3_valid⟩⟩,⟨leaf_adv330B0Span2p34_0_4_valid,⟨⟨⟨⟨leaf_adv330B0Span2p34_0_5_valid,leaf_adv330B0Span2p34_0_6_valid⟩,⟨leaf_adv330B0Span2p34_0_7_valid,leaf_adv330B0Span2p34_0_8_valid⟩⟩,⟨leaf_adv330B0Span2p34_0_9_valid,leaf_adv330B0Span2p34_0_10_valid⟩⟩,leaf_adv330B0Span2p34_0_11_valid⟩⟩⟩,⟨leaf_adv330B0Span2p34_0_12_valid,⟨⟨leaf_adv330B0Span2p34_0_13_valid,leaf_adv330B0Span2p34_0_14_valid⟩,leaf_adv330B0Span2p34_0_15_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p34_0_16_valid,⟨⟨⟨leaf_adv330B0Span2p34_0_17_valid,leaf_adv330B0Span2p34_0_18_valid⟩,leaf_adv330B0Span2p34_0_19_valid⟩,leaf_adv330B0Span2p34_0_20_valid⟩⟩,leaf_adv330B0Span2p34_0_21_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p34_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p34_0.orders model_adv330B0Span2p34_0.signs := by
    simpa only [model_adv330B0Span2p34_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p34_0.orders model_adv330B0Span2p34_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p34_0.orders model_adv330B0Span2p34_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p34_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p34_0_0_valid
    · exact cap_adv330B0Span2p34_0_1_valid
    · exact cap_adv330B0Span2p34_0_2_valid
    · exact cap_adv330B0Span2p34_0_3_valid
    · exact cap_adv330B0Span2p34_0_4_valid
    · exact cap_adv330B0Span2p34_0_5_valid
    · exact cap_adv330B0Span2p34_0_6_valid
    · exact cap_adv330B0Span2p34_0_7_valid
    · exact cap_adv330B0Span2p34_0_8_valid
    · exact cap_adv330B0Span2p34_0_9_valid
    · exact cap_adv330B0Span2p34_0_10_valid
  have hExtra : model_adv330B0Span2p34_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p34_0.extra.bound := by
    simp only [model_adv330B0Span2p34_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p34_0.signs i (model_adv330B0Span2p34_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p34_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p34_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p34_0 valid_adv330B0Span2p34_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p34_0 p ha hb X h

#print axioms solution
