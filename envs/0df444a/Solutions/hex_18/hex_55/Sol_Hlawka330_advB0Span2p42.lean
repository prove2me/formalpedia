-- Prove2me | solution 1 for Hlawka330.advB0Span2p42
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:13:48.01842+00:00
-- url     : https://prove2.me/submissions/ef822b11-b25e-43e1-959d-a340794bdd45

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
private def cap_adv330B0Span2p42_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_0_valid : cap_adv330B0Span2p42_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_1_valid : cap_adv330B0Span2p42_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_2_valid : cap_adv330B0Span2p42_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_3_valid : cap_adv330B0Span2p42_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_4_valid : cap_adv330B0Span2p42_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_5_valid : cap_adv330B0Span2p42_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_6_valid : cap_adv330B0Span2p42_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_7_valid : cap_adv330B0Span2p42_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p42_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_0_8_valid : cap_adv330B0Span2p42_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p42_0 : ChartReplay 64 96 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 13196540376613561636418777190233571874533845523300048416898313889268136825001723894685202166683822990063509191319131695610191738299159910945273324731366115966363647951227224810980313605709000718292414884734855747221173073586182010246324953973341074160237084655612772659611358879898859009554399435068008913446361507428892253044881591937640241550933545345818618829362634859919352963562119951085860249153582770170944164409390594959578930627538449679237915790262645128394612774392422019912300874980794893684275937668050138956432151367158354772126245742699627614888131783684768136856767926999711978807080435342132692505415649941748665224035761743618593819347608292419803715510158962769611235469982876437785610133196320250209921920968578917897862619351253382209548419529251259279583184305998957061479202759960667946418885707298868398081240269653795696815882612131778276106707156358106764280734797979702286482899992879600510998823037097892687606307916387511331132004506415023768745827172290723093731659044317678322107024666538982266486863808527320097090679013884688865386794892372422964431884563027660661142606357770129196682892540517687513086511806060462206358643796260178460924365501555153729296488320607280575675597779192166013031506672395587890890952462241730685203278021821353871646149103013979725578854715731459336275654323113422904170922611903623268607438250086725890176454963640754601434381420192112553318435249584508545923496845633833387276001146370932696753498782195200879785235928640509693212734610158866718981183858380971822046725050998628421368750092266398540737637067487754813818466940914311522477750660021157254592918884437050307957418045072631421544489919519401438470655262527911351735389845458899117893926742329511446559537446153751253075145785225206199832616988756471422283681389459893287028219117541968804790080551468675888626755645562631639841064221740101714292890655739558753954988552446757140739165287282964863064771395154214368036247223366380468161593866627532206495858374618857483320593281138917786063938503411274377970444661822775573983058168030137629709288538891129308363714695824254137657562847292328807226109428157992895790477756440275562458375289449869484199720042298419444727855538555750724956149643546336130928908707531363419460244780739605965980264452780634563864154818747655556194724107730281263503871779314125418164485436825302859246258574553169577878994117320113472357341450423940265635123104901016262059121674612854346006405521897925201604012235455498221025 j.val
  caps := ![cap_adv330B0Span2p42_0_0,cap_adv330B0Span2p42_0_1,cap_adv330B0Span2p42_0_2,cap_adv330B0Span2p42_0_3,cap_adv330B0Span2p42_0_4,cap_adv330B0Span2p42_0_5,cap_adv330B0Span2p42_0_6,cap_adv330B0Span2p42_0_7,cap_adv330B0Span2p42_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p42_0_0 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 539609381262559326186519342251100447262355431810280116366618607313824583702322833810849737481762279262499107696787727770434160583273962280726086843921428994074809631868455549628071448752274334795206714834642108233321147560231032395809489528983682 (-2054932098007860973977/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_1 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3488868674636513769018430522936700823930831247405085677421877712630604790685869866798202337769160546955218512144347723494964069714796311087633519514818616302309283981564263343304534555136830877524421732386171817196800614841620103273020319407067265 (-401836448951999241/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_2 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3449113191179742683102603035518945360637934162464554879803197117941692352053245542723870040440987140366643767859479594853115650673212445692561537438248265679701738426022169292836828897308016392582849718526658344416928264439966089737584420465803523 (-7945150695718223319/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_3 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2591230469516152091755943853947369132384619500633301029975940859522593477560485107644664527988838986327972508107502067095997832928670607353597467738601592630177400368475004676985204012357269675569287991834445435630128403826648209122467440954499205 (-1025572086020642482941/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_4 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2593290130614901382262146100499151331561441539792589471310648325930183764426541416244822891783287481620736094723633227417990418682015146663648132741462747034174710775972625229114264456831636772969396602344745146972786581165567216512463661434220674 (-103573440270819618153/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_5 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2463514238325085540716716204711211904435906919249929190068509919061340112418821085512845341974353585865777452764677479613619413040321902726789014174282575455258022182271606894452342837430545249663833062945338487978763980556039319008384812275757186 (-406926927996738296619/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_6 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 1978819499018539715445399157460668418533502861565809421177026009783466181389640200624365554895833264220283419290523984851799591672567032975462950808902080023455364229294897869489669057739541244745431402542721170350213884201532624450412395499868421 (-2087272107349514444877/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_7 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2348269824863573251228134319267991357741585447902518294145713290289890102943065277505105182792292103027525317754548771804665127655389083514337332316230945725991167734455595753176925039551660419235098872567491881689589912689718635052731995699085442 (-409853016429856517181/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_8 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3274901260005244850959130337171164906393785801113789639598061822672090026689303154804720094228738619904860745299008072706605943734413139172688112991010751826899861470568163493906955499172185059055380852649867175712035540386920427615962026993135751 (-412691880673668434553/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_9 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3536860718733774633110239748698335034170403535615300948329099176828482482688080434562016065744438706696988806664257846355050703651157147503864743590569998228960154262002837493873054608071059820326618452269447210342655766799428528657354964441661958 (-2036820047803277449569/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_10 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3533266138015824822119738290706413949317484723684249367234907876729073463324880749546631108039452778900902014794714023605264993274879905101419440481449541088619840915977109398286953557870815754796020072248468867359618651832619698442995389315019013 (-1017374998959147211701/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_11 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2666280352445577778440253743807777591120359662017242895505150243507044109637625206870923517058903941310250990302263265951098871317610353916143614468112798416660301223867022312932607276363237124906585902326138521547581301042781677554892846410600578 (-407711526565561888191/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_12 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2556571693309925399771370044545992963206390334880351582795385315828471864246638832036535329332670711672341262320987824862245765090726645281916998303481309202659366397375912774124904493616744492814147070887319550305580805669696638905419603649708162 (-2057059654813084165077/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_13 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 1771678021365097431236458700129315695960451428333469928129242758548174277559598549275479720284485121816793401223742669245098303155717334558233386778358328985018895608964927358597388980093089473473352872277031195266133215577938423432140670135828610 (-16607509484749385067/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_14 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2127070141124973023704820552992983981548163350392978804778074800870196263548172330889069651612314461122729959685423992059947820267772701593039433493776690624170188515513308123195853274634875181300782182717148464032650243462786789671238580697284864 (-5194167135841752549/1250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_15 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3515669899100739141429085724170250296768377641247827145242675258317945560779804069664821775085718560215167131184613472838205019734283040541922384305394417993374095975647060366235247305373505415462264880984275005079008231056002994431155617635348608 (-20246166185219487/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_16 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 3442021731783444093770031888077279235373021497769895453435069340708526732569152781750852313426271531914783390691533200897603578680295190384885669355196223020012127503741796025027219998264848538554150160790520203417824358907756064313071422432817282 (-61943869834665951123/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_17 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2163931393754697834340675362313158385334059926116096400165234995130150836311367198982251089925392580169912891240568856802484488921125484577436748456104980544674104895063051345328031716699696466289942988292333106574487779549289402694839119446093954 (-209482062222884061/50000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_18 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2452086277417452714569526910587939770308591080186563924967050993879392207644917973373145825100977058389485903940850860094738987180130299486590662630092938081050229926327382566336867975203953007463443518067217069199946050797461329145148699281727618 (-2060766967511918121/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_19 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 2450235747130740215783243702307447966746490576053937485968960466940099660545846598295863615646079050311949510912455142672450407021499668383984836029075658360231179997923878626014285964619688201529041897122958331862220268547787394312950847570157698 (-417731354489617887/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_0_20 : ReplayLeaf 96 9 := (decodeReplayLeaf 16 1711386850693321645760181421566907146716465888532601980791164438569946934585637240816573281308536761477777916097431423043182536451956325345522300088818254542609009214545160783383946211178525767418399904678123892558598312706931114234582593696858242 (-409154450030734400607/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p42_0 : ChartTree 96 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p42_0_0)
            (.leaf leaf_adv330B0Span2p42_0_1))
          (.leaf leaf_adv330B0Span2p42_0_2))
        (.leaf leaf_adv330B0Span2p42_0_3))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p42_0_4)
          (.leaf leaf_adv330B0Span2p42_0_5))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p42_0_6)
          (.leaf leaf_adv330B0Span2p42_0_7))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p42_0_8)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p42_0_9)
          (.leaf leaf_adv330B0Span2p42_0_10)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv330B0Span2p42_0_11)
          (.leaf leaf_adv330B0Span2p42_0_12))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv330B0Span2p42_0_13)
                (.leaf leaf_adv330B0Span2p42_0_14))
              (.leaf leaf_adv330B0Span2p42_0_15))
            (.leaf leaf_adv330B0Span2p42_0_16))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p42_0_17)
              (.split 2 false
                (.leaf leaf_adv330B0Span2p42_0_18)
                (.leaf leaf_adv330B0Span2p42_0_19)))
            (.leaf leaf_adv330B0Span2p42_0_20)))))

private theorem support_adv330B0Span2p42_0 : ∀ j, ((model_adv330B0Span2p42_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p42_0_0_valid : leaf_adv330B0Span2p42_0_0.Valid model_adv330B0Span2p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p42_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_1_valid : leaf_adv330B0Span2p42_0_1.Valid model_adv330B0Span2p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p42_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_2_valid : leaf_adv330B0Span2p42_0_2.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p42_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_3_valid : leaf_adv330B0Span2p42_0_3.Valid model_adv330B0Span2p42_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p42_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_4_valid : leaf_adv330B0Span2p42_0_4.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p42_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_5_valid : leaf_adv330B0Span2p42_0_5.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p42_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_6_valid : leaf_adv330B0Span2p42_0_6.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p42_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_7_valid : leaf_adv330B0Span2p42_0_7.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p42_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_8_valid : leaf_adv330B0Span2p42_0_8.Valid model_adv330B0Span2p42_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p42_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_9_valid : leaf_adv330B0Span2p42_0_9.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p42_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_10_valid : leaf_adv330B0Span2p42_0_10.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p42_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_11_valid : leaf_adv330B0Span2p42_0_11.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span2p42_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_12_valid : leaf_adv330B0Span2p42_0_12.Valid model_adv330B0Span2p42_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p42_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_13_valid : leaf_adv330B0Span2p42_0_13.Valid model_adv330B0Span2p42_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p42_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_14_valid : leaf_adv330B0Span2p42_0_14.Valid model_adv330B0Span2p42_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p42_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_15_valid : leaf_adv330B0Span2p42_0_15.Valid model_adv330B0Span2p42_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p42_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_16_valid : leaf_adv330B0Span2p42_0_16.Valid model_adv330B0Span2p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p42_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_17_valid : leaf_adv330B0Span2p42_0_17.Valid model_adv330B0Span2p42_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p42_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_18_valid : leaf_adv330B0Span2p42_0_18.Valid model_adv330B0Span2p42_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p42_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_19_valid : leaf_adv330B0Span2p42_0_19.Valid model_adv330B0Span2p42_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv330B0Span2p42_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_0_20_valid : leaf_adv330B0Span2p42_0_20.Valid model_adv330B0Span2p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv330B0Span2p42_0_20 (by decide +kernel)

private theorem valid_adv330B0Span2p42_0 : tree_adv330B0Span2p42_0.Valid model_adv330B0Span2p42_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p42_0_0_valid,leaf_adv330B0Span2p42_0_1_valid⟩,leaf_adv330B0Span2p42_0_2_valid⟩,leaf_adv330B0Span2p42_0_3_valid⟩,⟨⟨leaf_adv330B0Span2p42_0_4_valid,leaf_adv330B0Span2p42_0_5_valid⟩,⟨leaf_adv330B0Span2p42_0_6_valid,leaf_adv330B0Span2p42_0_7_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p42_0_8_valid,⟨leaf_adv330B0Span2p42_0_9_valid,leaf_adv330B0Span2p42_0_10_valid⟩⟩,⟨⟨leaf_adv330B0Span2p42_0_11_valid,leaf_adv330B0Span2p42_0_12_valid⟩,⟨⟨⟨⟨leaf_adv330B0Span2p42_0_13_valid,leaf_adv330B0Span2p42_0_14_valid⟩,leaf_adv330B0Span2p42_0_15_valid⟩,leaf_adv330B0Span2p42_0_16_valid⟩,⟨⟨leaf_adv330B0Span2p42_0_17_valid,⟨leaf_adv330B0Span2p42_0_18_valid,leaf_adv330B0Span2p42_0_19_valid⟩⟩,leaf_adv330B0Span2p42_0_20_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p42_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p42_0.orders model_adv330B0Span2p42_0.signs := by
    simpa only [model_adv330B0Span2p42_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p42_0.orders model_adv330B0Span2p42_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p42_0.orders model_adv330B0Span2p42_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p42_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p42_0_0_valid
    · exact cap_adv330B0Span2p42_0_1_valid
    · exact cap_adv330B0Span2p42_0_2_valid
    · exact cap_adv330B0Span2p42_0_3_valid
    · exact cap_adv330B0Span2p42_0_4_valid
    · exact cap_adv330B0Span2p42_0_5_valid
    · exact cap_adv330B0Span2p42_0_6_valid
    · exact cap_adv330B0Span2p42_0_7_valid
    · exact cap_adv330B0Span2p42_0_8_valid
  have hExtra : model_adv330B0Span2p42_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p42_0.extra.bound := by
    simp only [model_adv330B0Span2p42_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p42_0.signs i (model_adv330B0Span2p42_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p42_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p42_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p42_0 valid_adv330B0Span2p42_0
private def model_adv330B0Span2p42_1 : ChartReplay 64 16 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 614167175703879335972337857909277201983833278053430162004563490910949794268436092815833711443655195042783344931573525033735948429277236812512549008351936739044584008846332422942174715785253567206266248530273761313851971350298312384225385906315255313042425367470703472709446593721666720028325189509084632013756161735844883080984943046850818983899839566335260031054024568109644566477504431760369302148380328620334764 j.val
  caps := ![cap_adv330B0Span2p42_0_0,cap_adv330B0Span2p42_0_5,cap_adv330B0Span2p42_0_4,cap_adv330B0Span2p42_0_2,cap_adv330B0Span2p42_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p42_1_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3548377056879574576779390832773061419965728326137760522924122139076034969328723212724143024592446920303074447274298009932855206417608482707532121226707637560501413094990947637368995454877773722322477941320401799828316166381042544036284025999307264 (-208585939074517905567/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_1_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2303056024607931522048008981015451621238088276022966644478951089531493031505432871666613614387448037865872422580855924217195620467885397980305287290571925614223570704531415683303408694927783213295635443307697945737774959202957734531444547155103877 (-2004997994985207024741/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_1_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2597041227343504044495302092408856246892214663939797428112864720155441833720959298797864083801083267136007803757272719442122019918526209164224094343697392008077122134146247112224217143406613640104110515515294008011484170930735707502520437659828739 (-2006862514914815840271/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_1_3 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2417037865164736625764374479169265957476935249245780772067791969979112564817254273010437750731750597479799076992566883995777361596232687508496553014962070471928628631624662820334006084443376103590887381652459286444187372130691440893465875190018564 (-257486014257921931467/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p42_1 : ChartTree 16 5 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_adv330B0Span2p42_1_0)
      (.leaf leaf_adv330B0Span2p42_1_1))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p42_1_2)
      (.leaf leaf_adv330B0Span2p42_1_3))

private theorem support_adv330B0Span2p42_1 : ∀ j, ((model_adv330B0Span2p42_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p42_1_0_valid : leaf_adv330B0Span2p42_1_0.Valid model_adv330B0Span2p42_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_adv330B0Span2p42_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_1_1_valid : leaf_adv330B0Span2p42_1_1.Valid model_adv330B0Span2p42_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p42_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_1_2_valid : leaf_adv330B0Span2p42_1_2.Valid model_adv330B0Span2p42_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p42_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_1_3_valid : leaf_adv330B0Span2p42_1_3.Valid model_adv330B0Span2p42_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p42_1_3 (by decide +kernel)

private theorem valid_adv330B0Span2p42_1 : tree_adv330B0Span2p42_1.Valid model_adv330B0Span2p42_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p42_1_0_valid,leaf_adv330B0Span2p42_1_1_valid⟩,⟨leaf_adv330B0Span2p42_1_2_valid,leaf_adv330B0Span2p42_1_3_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p42_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p42_1.orders model_adv330B0Span2p42_1.signs := by
    simpa only [model_adv330B0Span2p42_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p42_1.orders model_adv330B0Span2p42_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p42_1.orders model_adv330B0Span2p42_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p42_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p42_0_0_valid
    · exact cap_adv330B0Span2p42_0_5_valid
    · exact cap_adv330B0Span2p42_0_4_valid
    · exact cap_adv330B0Span2p42_0_2_valid
    · exact cap_adv330B0Span2p42_0_6_valid
  have hExtra : model_adv330B0Span2p42_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p42_1.extra.bound := by
    simp only [model_adv330B0Span2p42_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p42_1.signs i (model_adv330B0Span2p42_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p42_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p42_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p42_1 valid_adv330B0Span2p42_1
private def model_adv330B0Span2p42_2 : ChartReplay 64 29 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3019534197452345187500675709778985196374561743025863741814244470400917438716790623402519581140267674338065955898911261450040365940098077351585998353024046302790001828446625406013505221992860363949989664261528744513074410435090106509615582507728382348790989236781267812698965947357155196892829558218711034179844045205647182063453624500634088014835353123938521414182501400805741107641026781487572552340256717761207962394091664639648117044918028173345985101168119438527491207213479207009989618711740006587086409121969503094569659685536151772394238681583721835260965383585644236347832475607917219939513703358344789055497375886260732429719501568663768799015805504481826299545276658625352866384213921495776343003538322526242618626329531892816205440640450048 j.val
  caps := ![cap_adv330B0Span2p42_0_0,cap_adv330B0Span2p42_0_2,cap_adv330B0Span2p42_0_3,cap_adv330B0Span2p42_0_4,cap_adv330B0Span2p42_0_5,cap_adv330B0Span2p42_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p42_2_0 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 391913538794486312229438573110515357102177453793571784882476261938522268004436974755382821070344084358389220885890636641026103195386367770875977264976434235142983001816129396302065072278021835068027403781062548473715670603897705069821473324916992 (-1031301675161248449573/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_2_1 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3540500074126763785697029576080943765322461652622499153314417311262992408857502558141178595353283071270475642225905167832806139870760791362388528823715232863326865859553090594042887447249879027768329733822082257095619359957481001733018811582185728 (-1019457940649368809573/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_2_2 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3323671117567327873306524144285247419729653629323986740991357843991511646975160089202066329260859660778079488157978392260474493629218916021770351298463999725159698704874844645580424081586432689490745367329009753031413431351653036041666131391914240 (-498940254824035153341/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_2_3 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 2070263919636975116802474203894979323991170789905265575845960127432976008066037067876397918183414031939688597113733612162004894124562374357857899903251572428868194973882685669652540858275844547978318217286997057244351765815746243076268256007229570 (-128554492054236919641/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_2_4 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 2070263893590043738366011915798140455271675626442757957025485290271632314092209714801745090460591717103439160318608503651687292390216582343728021284678751915123572415394474776862317648681426674890164545792046503167302337133979108564066592790302848 (-128554492579888797501/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_2_5 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 2046844081757367612993976692830278151291328555093181463861815224928197130526354811278479337200555125627515044756762652863350274432192788074667512281397928565387600331973750891033665586888640660545259183916563296265447907953651174542882057944436997 (-2095071424622227527381/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p42_2 : ChartTree 29 6 :=
  .split 0 false
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p42_2_0)
          (.leaf leaf_adv330B0Span2p42_2_1))
        (.leaf leaf_adv330B0Span2p42_2_2))
      (.leaf leaf_adv330B0Span2p42_2_3))
    (.split 0 true
      (.leaf leaf_adv330B0Span2p42_2_4)
      (.leaf leaf_adv330B0Span2p42_2_5))

private theorem support_adv330B0Span2p42_2 : ∀ j, ((model_adv330B0Span2p42_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p42_2_0_valid : leaf_adv330B0Span2p42_2_0.Valid model_adv330B0Span2p42_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p42_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_2_1_valid : leaf_adv330B0Span2p42_2_1.Valid model_adv330B0Span2p42_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p42_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_2_2_valid : leaf_adv330B0Span2p42_2_2.Valid model_adv330B0Span2p42_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p42_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_2_3_valid : leaf_adv330B0Span2p42_2_3.Valid model_adv330B0Span2p42_2 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p42_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_2_4_valid : leaf_adv330B0Span2p42_2_4.Valid model_adv330B0Span2p42_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p42_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_2_5_valid : leaf_adv330B0Span2p42_2_5.Valid model_adv330B0Span2p42_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p42_2_5 (by decide +kernel)

private theorem valid_adv330B0Span2p42_2 : tree_adv330B0Span2p42_2.Valid model_adv330B0Span2p42_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p42_2_0_valid,leaf_adv330B0Span2p42_2_1_valid⟩,leaf_adv330B0Span2p42_2_2_valid⟩,leaf_adv330B0Span2p42_2_3_valid⟩,⟨leaf_adv330B0Span2p42_2_4_valid,leaf_adv330B0Span2p42_2_5_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p42_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p42_2.orders model_adv330B0Span2p42_2.signs := by
    simpa only [model_adv330B0Span2p42_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p42_2.orders model_adv330B0Span2p42_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p42_2.orders model_adv330B0Span2p42_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p42_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p42_0_0_valid
    · exact cap_adv330B0Span2p42_0_2_valid
    · exact cap_adv330B0Span2p42_0_3_valid
    · exact cap_adv330B0Span2p42_0_4_valid
    · exact cap_adv330B0Span2p42_0_5_valid
    · exact cap_adv330B0Span2p42_0_6_valid
  have hExtra : model_adv330B0Span2p42_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p42_2.extra.bound := by
    simp only [model_adv330B0Span2p42_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p42_2.signs i (model_adv330B0Span2p42_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p42_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p42_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p42_2 valid_adv330B0Span2p42_2
private def cap_adv330B0Span2p42_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p42_3_3_valid : cap_adv330B0Span2p42_3_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p42_3_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p42_3 : ChartReplay 64 13 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 389717299282541211487587658866725038470531727692010750141530794589093528215870044672102831730870387067628174034987466563879460391454839415614975388244267797623246601423048945562383384764659982483885095742487505944768868392143705880704747120587422725311774592766658547497490347489219575889280289489640848843489741988762996301172724137791 j.val
  caps := ![cap_adv330B0Span2p42_0_0,cap_adv330B0Span2p42_0_4,cap_adv330B0Span2p42_0_5,cap_adv330B0Span2p42_3_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p42_3_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3563620111826205192657169844818457425639104124524040613759197031274196574139802787567141865039158477470608431750519675998670006262684722782328405489895342921981115210811870668593453930961630465058682305584536019629197262113157970651903881096405248 (-1043039181811960502697/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_3_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 2346682238349126382252587496690914403394995370270572161036462325152399928259002199596929991183801851446293151844034842409663518147336558608404540119500751634538890320321536333861679830494567980290784042792227645251461521794779814066122756666224769 (-499069949952911949/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_3_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 2511781233829976380147558364511586243745046251116824491055131126319801145616995120641083525421223458607196287618582646522229363459443219609934595214313211446609937331029929299000875390071058987410594406282250241616759170108386831809167489797701891 (-4173502032898183653/1000000000000000000:ℚ) true)

private def tree_adv330B0Span2p42_3 : ChartTree 13 4 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_adv330B0Span2p42_3_0)
      (.leaf leaf_adv330B0Span2p42_3_1))
    (.leaf leaf_adv330B0Span2p42_3_2)

private theorem support_adv330B0Span2p42_3 : ∀ j, ((model_adv330B0Span2p42_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p42_3_0_valid : leaf_adv330B0Span2p42_3_0.Valid model_adv330B0Span2p42_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p42_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_3_1_valid : leaf_adv330B0Span2p42_3_1.Valid model_adv330B0Span2p42_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p42_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_3_2_valid : leaf_adv330B0Span2p42_3_2.Valid model_adv330B0Span2p42_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv330B0Span2p42_3_2 (by decide +kernel)

private theorem valid_adv330B0Span2p42_3 : tree_adv330B0Span2p42_3.Valid model_adv330B0Span2p42_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p42_3_0_valid,leaf_adv330B0Span2p42_3_1_valid⟩,leaf_adv330B0Span2p42_3_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p42_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p42_3.orders model_adv330B0Span2p42_3.signs := by
    simpa only [model_adv330B0Span2p42_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p42_3.orders model_adv330B0Span2p42_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p42_3.orders model_adv330B0Span2p42_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p42_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p42_0_0_valid
    · exact cap_adv330B0Span2p42_0_4_valid
    · exact cap_adv330B0Span2p42_0_5_valid
    · exact cap_adv330B0Span2p42_3_3_valid
  have hExtra : model_adv330B0Span2p42_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p42_3.extra.bound := by
    simp only [model_adv330B0Span2p42_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p42_3.signs i (model_adv330B0Span2p42_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p42_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p42_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p42_3 valid_adv330B0Span2p42_3
private def model_adv330B0Span2p42_4 : ChartReplay 64 14 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 108048970418752731870721109024355275244734544718233145749422750024529408192762653967753995974329847508349902980786983804835465735269878478415591880346579879508386618292835245241923836703256847070302038106770469182615289518573813597750437348885016221186880001406077784721386284616449163284984581041125943220964243929747524732139901015114834393567742781376829312544 j.val
  caps := ![cap_adv330B0Span2p42_0_0,cap_adv330B0Span2p42_0_2,cap_adv330B0Span2p42_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p42_4_0 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 300428458916168475055460806319522087809193125845111230005131689172456039291595855317692429871305108766211416438123386249258217156829024458997137001486492346030856671891456050327834613765830202738210706160864033749185191096435436045472126448775301 (-2065742948174097533247/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_4_1 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 1577160814130567840385738562027636915376585138428442606196220455446624172591709638674573210314254769083345813229607306130094396359827575031865074391991817199872565564590323029504271743912250794091165382872790096707482000856186240575306894318125189 (-1045093014911570657373/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p42_4_2 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 1418683078840773383962260171655017023021128800703055454598495193659237112908707590341615152358090479635251571821412236765572591976959818546693673687662829970999702635415084518946145764737062451592319725113902759136605504881007795192360759197860610 (-83015931611396667/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p42_4 : ChartTree 14 3 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv330B0Span2p42_4_0)
      (.leaf leaf_adv330B0Span2p42_4_1))
    (.leaf leaf_adv330B0Span2p42_4_2)

private theorem support_adv330B0Span2p42_4 : ∀ j, ((model_adv330B0Span2p42_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p42_4_0_valid : leaf_adv330B0Span2p42_4_0.Valid model_adv330B0Span2p42_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p42_4_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_4_1_valid : leaf_adv330B0Span2p42_4_1.Valid model_adv330B0Span2p42_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p42_4_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p42_4_2_valid : leaf_adv330B0Span2p42_4_2.Valid model_adv330B0Span2p42_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p42_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p42_4_2 (by decide +kernel)

private theorem valid_adv330B0Span2p42_4 : tree_adv330B0Span2p42_4.Valid model_adv330B0Span2p42_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p42_4_0_valid,leaf_adv330B0Span2p42_4_1_valid⟩,leaf_adv330B0Span2p42_4_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p42_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p42_4.orders model_adv330B0Span2p42_4.signs := by
    simpa only [model_adv330B0Span2p42_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p42_4.orders model_adv330B0Span2p42_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p42_4.orders model_adv330B0Span2p42_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p42_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p42_0_0_valid
    · exact cap_adv330B0Span2p42_0_2_valid
    · exact cap_adv330B0Span2p42_0_3_valid
  have hExtra : model_adv330B0Span2p42_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p42_4.extra.bound := by
    simp only [model_adv330B0Span2p42_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p42_4.signs i (model_adv330B0Span2p42_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p42_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p42_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p42_4 valid_adv330B0Span2p42_4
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
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p42_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p42_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p42_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p42_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p42_4 p ha hb X h

#print axioms solution
