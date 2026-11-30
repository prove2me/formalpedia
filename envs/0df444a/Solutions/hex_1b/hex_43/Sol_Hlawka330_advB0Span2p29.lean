-- Prove2me | solution 1 for Hlawka330.advB0Span2p29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:46:51.786329+00:00
-- url     : https://prove2.me/submissions/09672b76-70f8-4361-b70d-c3b1feec3591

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
private def cap_adv330B0Span2p29_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_0_valid : cap_adv330B0Span2p29_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_1_valid : cap_adv330B0Span2p29_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_2_valid : cap_adv330B0Span2p29_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_3_valid : cap_adv330B0Span2p29_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_4_valid : cap_adv330B0Span2p29_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_5_valid : cap_adv330B0Span2p29_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p29_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_0_6_valid : cap_adv330B0Span2p29_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p29_0 : ChartReplay 64 54 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 477237206089144491579630976924779207059355937601093676107099531488609800069717898320892299812328636109090052958476941532488134085029343350752486727278946266719914797161181485387820286207715424686822620506477794884402611434147623074552244595180787918100687130725840602742056536069113492971222332206864429440294286821428134140691649416584049667689234948296385448181750745204371791105229644050830714580639113181222309927956298729929248009212742895974652297718231504408078202704966484445147779743808538375699620252751956650799366953123261711378840860035526651825867340625250806762155755281384476050865368362419952213682076983821358045041639446787169382372807480797482390033085468776321231280099182937496966516385876048248884656456933106885108802986344095635557647521344775713615435103480905702395602499286003585078769963453735142460543679788417673460077138337542601134433197215709303899778397501382521760215849409483548696773387633140937711335365984406528510709092215471001008263744092947707070611172561152383041985938782019494210576887147403457039740603756048997204524148949295300703639206877257993899628172545894598423101102543043629714127974371156563448662104594209748644796613551071897718095406872211015445685287093931986721115450520522047843889668220528552978836149172390826786599383430580024627427052874501065743132176193765464191267445441896612725848764056923135486583567551596208375259484284268 j.val
  caps := ![cap_adv330B0Span2p29_0_0,cap_adv330B0Span2p29_0_1,cap_adv330B0Span2p29_0_2,cap_adv330B0Span2p29_0_3,cap_adv330B0Span2p29_0_4,cap_adv330B0Span2p29_0_5,cap_adv330B0Span2p29_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p29_0_0 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 415802377720493979466256796486313023415872266466076065069761728605395025006863815278433852793969515673036151877666524548835727030516462186606718949841149628870961369048782661896411591071319200334436694784394542341949572485579199208026948249526528 (-129963548660063728917/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_1 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 926531155174444195828928613335458641338560126676242294617210334129264038857479722471097027619642608566635222805099698230122405977703609434395365266520092192021830242550609843230879433242237035772985080653466680929209559122911771091629511404470402 (-259307558536915434249/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_2 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 362840943773266808244967808901164732267050040891496723865170260503555347178989510768619586669987947097701551894565296794280780002220898877236833347892083606869355292108570812433500457777717355740006542756550432966942987698909430573820326206120192 (-130984215439904140659/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_3 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 323004532500703568180642169054250312459579232996318959229602307511695106022175250912923491996946502537059521891972604020434230724847581080595572302072727284974722251261292987792419828475195882032486229030111340834927514029024537193110816801997058 (-1037227747005397012923/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_4 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2877918077440496356293547588808995888868505843265576429082307703870575378528215464460889595066717213196841726924779337376961387047593153123081754690466630801295552222358470458943875238074785282556882658098254373660058906582330345216824752539512962 (-39629736154640001/9765625000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_5 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 907209880088027753955979425577869857549759775351994746382446762742805782622478305048433021117639093114510359400896925455806023777724719916314251975310026746630517463377316163961716269844099448935158903731394336223920281058299852736103055855788162 (-4063589455292449929/976562500000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_6 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2638863118054252563388794400611546446151973471613658083891646629999965806654928217288867760196002269858675224631503101157384029850985159786718109077638026864186967619339513245607450571655200810936244301760546446479813653627385547867715572434878592 (-405604922668892816211/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_7 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1807684726270158825238196358489385432555146165865590303534523451043466896781522556763980989164101899061003672811172865323007162556886025304898648606855827167431565986204795876006958709169348182349415243549157115516393958124691903448749005646225538 (-8236216618729786563/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_8 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3497762607731132204965949623924867220294895015805269578245805805542616681118168311748018752986218211486691853757004837439095730801717378966941622537512301532260712146915392690231383801996138233000985106542631567603257782618398213405219045342474370 (-1007152055431158621/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_9 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1583783376668193042896246238960756846959070218911494831204390813540788417883225212881727250314529256627209185630789263249027711095438374222055798830458699177803493588382494247998523030147129879091449877328348694346252880891483847324062849290182786 (-16233824400925220103/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_10 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2090597091960513177423802420972996050556553351936038201547534933873921061823127790609422381278492328989891273645178044344651683135955535781389019156085617323886417352579784881732973257825066277179318289119724340844149909049141462338019482935890180 (-126970823908186727973/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_11 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2953276955116864714450554410601366902673552580916597019089398129598310669867706295805450282666060862334995561280531816356842901425385057909398801966614363795166761530793545493862432874372638965612243480709859395653625116514958298939076642489266306 (-2005764363330294684237/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_0_12 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3332792440372879973854152355045705249743221398899502015234591094672695519520424226599930031059449145604394258113721476529075314005727284789520147869992198763255351396488899724849552827827895203528450883276470214621292568954957662472329749456457858 (-38386010008154451/10000000000000000:ℚ) true)

private def tree_adv330B0Span2p29_0 : ChartTree 54 7 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p29_0_0)
          (.leaf leaf_adv330B0Span2p29_0_1))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p29_0_2)
          (.leaf leaf_adv330B0Span2p29_0_3)))
      (.split 1 false
        (.leaf leaf_adv330B0Span2p29_0_4)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p29_0_5)
            (.leaf leaf_adv330B0Span2p29_0_6))
          (.leaf leaf_adv330B0Span2p29_0_7))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p29_0_8)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p29_0_9)
            (.leaf leaf_adv330B0Span2p29_0_10))
          (.leaf leaf_adv330B0Span2p29_0_11)))
      (.leaf leaf_adv330B0Span2p29_0_12))

private theorem support_adv330B0Span2p29_0 : ∀ j, ((model_adv330B0Span2p29_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p29_0_0_valid : leaf_adv330B0Span2p29_0_0.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p29_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_1_valid : leaf_adv330B0Span2p29_0_1.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p29_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_2_valid : leaf_adv330B0Span2p29_0_2.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p29_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_3_valid : leaf_adv330B0Span2p29_0_3.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p29_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_4_valid : leaf_adv330B0Span2p29_0_4.Valid model_adv330B0Span2p29_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv330B0Span2p29_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_5_valid : leaf_adv330B0Span2p29_0_5.Valid model_adv330B0Span2p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p29_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_6_valid : leaf_adv330B0Span2p29_0_6.Valid model_adv330B0Span2p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p29_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_7_valid : leaf_adv330B0Span2p29_0_7.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p29_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_8_valid : leaf_adv330B0Span2p29_0_8.Valid model_adv330B0Span2p29_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p29_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_9_valid : leaf_adv330B0Span2p29_0_9.Valid model_adv330B0Span2p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p29_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_10_valid : leaf_adv330B0Span2p29_0_10.Valid model_adv330B0Span2p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p29_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_11_valid : leaf_adv330B0Span2p29_0_11.Valid model_adv330B0Span2p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p29_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_0_12_valid : leaf_adv330B0Span2p29_0_12.Valid model_adv330B0Span2p29_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p29_0_12 (by decide +kernel)

private theorem valid_adv330B0Span2p29_0 : tree_adv330B0Span2p29_0.Valid model_adv330B0Span2p29_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p29_0_0_valid,leaf_adv330B0Span2p29_0_1_valid⟩,⟨leaf_adv330B0Span2p29_0_2_valid,leaf_adv330B0Span2p29_0_3_valid⟩⟩,⟨leaf_adv330B0Span2p29_0_4_valid,⟨⟨leaf_adv330B0Span2p29_0_5_valid,leaf_adv330B0Span2p29_0_6_valid⟩,leaf_adv330B0Span2p29_0_7_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p29_0_8_valid,⟨⟨leaf_adv330B0Span2p29_0_9_valid,leaf_adv330B0Span2p29_0_10_valid⟩,leaf_adv330B0Span2p29_0_11_valid⟩⟩,leaf_adv330B0Span2p29_0_12_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p29_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p29_0.orders model_adv330B0Span2p29_0.signs := by
    simpa only [model_adv330B0Span2p29_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p29_0.orders model_adv330B0Span2p29_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p29_0.orders model_adv330B0Span2p29_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p29_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p29_0_0_valid
    · exact cap_adv330B0Span2p29_0_1_valid
    · exact cap_adv330B0Span2p29_0_2_valid
    · exact cap_adv330B0Span2p29_0_3_valid
    · exact cap_adv330B0Span2p29_0_4_valid
    · exact cap_adv330B0Span2p29_0_5_valid
    · exact cap_adv330B0Span2p29_0_6_valid
  have hExtra : model_adv330B0Span2p29_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p29_0.extra.bound := by
    simp only [model_adv330B0Span2p29_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p29_0.signs i (model_adv330B0Span2p29_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p29_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p29_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p29_0 valid_adv330B0Span2p29_0
private def cap_adv330B0Span2p29_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p29_1_3_valid : cap_adv330B0Span2p29_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p29_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p29_1 : ChartReplay 64 54 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 572301450686271873956209639634151392110969866803260515466080959608479620950006775117853650738431896419904232900376823524334197369833682527766946867448209997558636255628248696305703476424066398302313399338889608478927890066096057196522174437085680697900010414587950987835856854641131432719164410405114770950349975220896486153575205755224930007105725723511705712322010254463841224656417885206758857584229386153786358837304116901722144725809229377136366568268379447101739132248899688357249571286569788301181876923754417181612669843484725865869211114844620282284749184755156972777513561096213167408635355265119152690555011135771338829070753201824391483223146523360187878011780565967851034392443443032939406690000621725307736174043382796853674414431756019518578347753245616304080412552212315668407807322534458747646459909134555029174835043445917010451140527545800770961275142270991918931947792438036680409226508765244216873998023630094942090128918291476128345209591174409470778413009180579969640320477585957414594637549391424149232087764310861088422632015591507806640505464292205686912454138460861011862164659335804134777251591981821150164203872683655831161909199555267295314209017634215818579171468326928998233638467345552551303067880744238323768892076980218176405801987538222511582541254344621591908496422783628600148609494601365649473837606603707130712325600833695106578372836231077473387147374545808 j.val
  caps := ![cap_adv330B0Span2p29_0_0,cap_adv330B0Span2p29_0_1,cap_adv330B0Span2p29_0_2,cap_adv330B0Span2p29_1_3,cap_adv330B0Span2p29_0_4,cap_adv330B0Span2p29_0_6,cap_adv330B0Span2p29_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p29_1_0 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 416433078116891440017494789325864717685692563351344010381300370904887263292108939540404373180200521931208489658385376229742743840666588933031867546149604753714050864326944070247920727128673399288039349932824363187047730326723713606690682595315968 (-1040148552327217463529/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_1 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1587247305978348223980066251880998921793836322605470416997340154662447499713077865147262441457517492049818243451630962737455934881047668300053262899643062958707947764093815556516065146744900768715188682728772352283382614358506605263392839146418306 (-4051945804809055023/976562500000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_2 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 742838193072057360947035644654702643539901430719519065863849032195066228546371597913379833764266408063127984220653304607614984992903304257030935524359146761953293791825262556922859113160535391514022457031524661335890395357911696555067201239367938 (-2093075246913602283921/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_3 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1020942790121648902592713355065418373571874770365014816854105559852811735320899618497815561825236421628089823492973740744093344044697639436444718377116875430426001368016597615702971302191523752872515543411961647970091022382941402525478642005774594 (-2091001276842257709303/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_4 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 958068441077347498538058369346757113997559228754160620051840303191493791203141688609962576826285994726867841777776783921336896209522241192330643241556712350522870978738638573607436833027566345912287417355749571061558901892995749575822124188500226 (-522922692590014289637/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_5 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 375448023217470164730580701993477638263775484390940876315267442570441681381187418983757837791708107547143422884231647938165743068507196802832553468376836679897412851672340513574263462505868606167424590737992486177952831262470382773027888210678018 (-2083418630235035290353/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_6 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3637461599468191718509395452195921302910616181266759399528180892190622671276847250965114838828304279111110068790307665757092678094470472000347085747903945983061746198619782978176625196206021638421350164345360516931721615306428870236546837890568322 (-1047377233699321179/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_7 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2147720747401219766751438300220446442591433778464683024061711603961061639719592152302230601220595596605970962757178255900868821460588913028397401383432044723240829610524823913090539996502020288663804656323413481818444293275192945647875856349520002 (-514592611475855567463/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_8 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1216153262481746462134710732785496529270867742789338784351415663998200364891214793916863385877433097213582437764246237795684279098613742037189642730519632095685844060022411735150566388727918697798533107593840585597558248382609123215777295909622020 (-130889247344543388327/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_9 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2878971519533166599793892576066302165468804454737272627939226448255560285467122873820676769563529060056971599262244451284156340837871430228753968167462422888188032181075994353684303012990283837176291608717622604103426886532804413265778963222294657 (-19975097227318117107/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_1_10 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3210706331540056729535428608562496041633076044473960234179251199887035217758040720619777752312915693518893841791830404462654299935184284639837962563252647486930290895077940743043644381586405566803635986940831396023619148178474070735477197537849474 (-115562069890165569/31250000000000000:ℚ) true)

private def tree_adv330B0Span2p29_1 : ChartTree 54 7 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p29_1_0)
          (.leaf leaf_adv330B0Span2p29_1_1))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_adv330B0Span2p29_1_2)
            (.split 2 true
              (.leaf leaf_adv330B0Span2p29_1_3)
              (.leaf leaf_adv330B0Span2p29_1_4)))
          (.leaf leaf_adv330B0Span2p29_1_5)))
      (.leaf leaf_adv330B0Span2p29_1_6))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p29_1_7)
        (.split 1 false
          (.leaf leaf_adv330B0Span2p29_1_8)
          (.leaf leaf_adv330B0Span2p29_1_9)))
      (.leaf leaf_adv330B0Span2p29_1_10))

private theorem support_adv330B0Span2p29_1 : ∀ j, ((model_adv330B0Span2p29_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p29_1_0_valid : leaf_adv330B0Span2p29_1_0.Valid model_adv330B0Span2p29_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p29_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_1_valid : leaf_adv330B0Span2p29_1_1.Valid model_adv330B0Span2p29_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p29_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_2_valid : leaf_adv330B0Span2p29_1_2.Valid model_adv330B0Span2p29_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv330B0Span2p29_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_3_valid : leaf_adv330B0Span2p29_1_3.Valid model_adv330B0Span2p29_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p29_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_4_valid : leaf_adv330B0Span2p29_1_4.Valid model_adv330B0Span2p29_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p29_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_5_valid : leaf_adv330B0Span2p29_1_5.Valid model_adv330B0Span2p29_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p29_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_6_valid : leaf_adv330B0Span2p29_1_6.Valid model_adv330B0Span2p29_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p29_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_7_valid : leaf_adv330B0Span2p29_1_7.Valid model_adv330B0Span2p29_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p29_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_8_valid : leaf_adv330B0Span2p29_1_8.Valid model_adv330B0Span2p29_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p29_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_9_valid : leaf_adv330B0Span2p29_1_9.Valid model_adv330B0Span2p29_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p29_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_1_10_valid : leaf_adv330B0Span2p29_1_10.Valid model_adv330B0Span2p29_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p29_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p29_1 : tree_adv330B0Span2p29_1.Valid model_adv330B0Span2p29_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p29_1_0_valid,leaf_adv330B0Span2p29_1_1_valid⟩,⟨⟨leaf_adv330B0Span2p29_1_2_valid,⟨leaf_adv330B0Span2p29_1_3_valid,leaf_adv330B0Span2p29_1_4_valid⟩⟩,leaf_adv330B0Span2p29_1_5_valid⟩⟩,leaf_adv330B0Span2p29_1_6_valid⟩,⟨⟨leaf_adv330B0Span2p29_1_7_valid,⟨leaf_adv330B0Span2p29_1_8_valid,leaf_adv330B0Span2p29_1_9_valid⟩⟩,leaf_adv330B0Span2p29_1_10_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p29_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p29_1.orders model_adv330B0Span2p29_1.signs := by
    simpa only [model_adv330B0Span2p29_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p29_1.orders model_adv330B0Span2p29_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p29_1.orders model_adv330B0Span2p29_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p29_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p29_0_0_valid
    · exact cap_adv330B0Span2p29_0_1_valid
    · exact cap_adv330B0Span2p29_0_2_valid
    · exact cap_adv330B0Span2p29_1_3_valid
    · exact cap_adv330B0Span2p29_0_4_valid
    · exact cap_adv330B0Span2p29_0_6_valid
    · exact cap_adv330B0Span2p29_0_3_valid
  have hExtra : model_adv330B0Span2p29_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p29_1.extra.bound := by
    simp only [model_adv330B0Span2p29_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p29_1.signs i (model_adv330B0Span2p29_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p29_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p29_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p29_1 valid_adv330B0Span2p29_1
private def model_adv330B0Span2p29_2 : ChartReplay 64 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 124279815962368947715635188221418335376796514660574225784625927747056077718175426978234473510790996202081227298596775710743661309394484613193018439041987693256318806211593983275134790647714381049231763235057572446902083872598868525673833267720420459771536021516950915806748259676142291625749190038873813589848166937801310344898938145982231986151362771830614890631413895921288797163095996017535064951617950245866748703877814787862109967010437092215929176910930481813330176751047196366593266124 j.val
  caps := ![cap_adv330B0Span2p29_0_0,cap_adv330B0Span2p29_0_2,cap_adv330B0Span2p29_0_1,cap_adv330B0Span2p29_0_5,cap_adv330B0Span2p29_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p29_2_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 346727608755418912939352085743098799817765143628527173102609864257164510020116345297967412046501782204890591972475363267565001666773342610274717722233648240016372915187980764754024885681990539545200735824169957041222633014385139192893563664539904 (-1024607909605424097333/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_2_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 929208180640725730904498661095862115788730873256384873925456395772777374903582119071225991800943803154820434895462322596232460974127428071893228013929071875815900733539878250265151602065516307487341035339722836557003214411858745223106121809453186 (-1015426992596923932831/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_2_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1131051035231577847981261847975003794642888547212177234438713348037037574873668390072588284446666276423155152693159343954807589755455311972734572272991323218406601055642053561201121885440580695255161664028590274856661711572076264720772548504551683 (-260607040988807581713/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_2_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2828304195114026321301587267479479548888978601346683303478465658671286369735263716644858381866977715353283212437437695993408230965384948522745876947044587393447138969541759544002004342477857945854881200006015404898812913598207656443562427586199682 (-2036553212897981301723/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p29_2_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3409722703372377976526831861259831271242141810940465675853653466217574824819742477365115682965192562205077016537570062990826755494908545606807932858423999985415189326364237336570927700449499970327673598117491795704353178824211889843381671399252098 (-16472152957069507059/4000000000000000000:ℚ) true)

private def tree_adv330B0Span2p29_2 : ChartTree 19 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p29_2_0)
          (.leaf leaf_adv330B0Span2p29_2_1))
        (.leaf leaf_adv330B0Span2p29_2_2))
      (.leaf leaf_adv330B0Span2p29_2_3))
    (.leaf leaf_adv330B0Span2p29_2_4)

private theorem support_adv330B0Span2p29_2 : ∀ j, ((model_adv330B0Span2p29_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p29_2_0_valid : leaf_adv330B0Span2p29_2_0.Valid model_adv330B0Span2p29_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p29_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_2_1_valid : leaf_adv330B0Span2p29_2_1.Valid model_adv330B0Span2p29_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p29_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_2_2_valid : leaf_adv330B0Span2p29_2_2.Valid model_adv330B0Span2p29_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p29_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_2_3_valid : leaf_adv330B0Span2p29_2_3.Valid model_adv330B0Span2p29_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p29_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p29_2_4_valid : leaf_adv330B0Span2p29_2_4.Valid model_adv330B0Span2p29_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p29_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p29_2_4 (by decide +kernel)

private theorem valid_adv330B0Span2p29_2 : tree_adv330B0Span2p29_2.Valid model_adv330B0Span2p29_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p29_2_0_valid,leaf_adv330B0Span2p29_2_1_valid⟩,leaf_adv330B0Span2p29_2_2_valid⟩,leaf_adv330B0Span2p29_2_3_valid⟩,leaf_adv330B0Span2p29_2_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p29_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p29_2.orders model_adv330B0Span2p29_2.signs := by
    simpa only [model_adv330B0Span2p29_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p29_2.orders model_adv330B0Span2p29_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p29_2.orders model_adv330B0Span2p29_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p29_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p29_0_0_valid
    · exact cap_adv330B0Span2p29_0_2_valid
    · exact cap_adv330B0Span2p29_0_1_valid
    · exact cap_adv330B0Span2p29_0_5_valid
    · exact cap_adv330B0Span2p29_0_6_valid
  have hExtra : model_adv330B0Span2p29_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p29_2.extra.bound := by
    simp only [model_adv330B0Span2p29_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p29_2.signs i (model_adv330B0Span2p29_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p29_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p29_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p29_2 valid_adv330B0Span2p29_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p29_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p29_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p29_2 p ha hb X h

#print axioms solution
