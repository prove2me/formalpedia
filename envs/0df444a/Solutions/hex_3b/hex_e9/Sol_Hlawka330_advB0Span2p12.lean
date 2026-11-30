-- Prove2me | solution 1 for Hlawka330.advB0Span2p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:21:28.067049+00:00
-- url     : https://prove2.me/submissions/d80feb78-83d9-4279-bf51-2a5fb9b38336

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
private def cap_adv330B0Span2p12_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_0_valid : cap_adv330B0Span2p12_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_1_valid : cap_adv330B0Span2p12_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_2_valid : cap_adv330B0Span2p12_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_3_valid : cap_adv330B0Span2p12_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_4_valid : cap_adv330B0Span2p12_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_5_valid : cap_adv330B0Span2p12_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p12_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p12_0_6_valid : cap_adv330B0Span2p12_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p12_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p12_0 : ChartReplay 64 53 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 7101586720093235862690960284904669360950020692558447063384870256666039222341052029669935443910107663838369970614729878819439323356509741406319773250812046123326562161318614302593099419226693904771554057311409332863774359460366048862471855760596276388443005593609561366342183130860232031041656155234782567963154674557580773579555792645096227667019061282095710992429812957696262244975464455667209558058179573087551267113010816509027753938631252705857814846094919735004424646674185860807015211168351209126261083835332706798038915411830978331928950975134979496634014883298470328595388971590076702983759320964491030618754444246873544060603580511203654568326932543037810751086606140218692727839217847890282261484960608354593271515629736753427920584089139679121519171223448425373224955226756754913009102273832402048011091979349473231493668727403761374900126385149911715444494875557819052584107480065041761281301801350004254814020157454653790139445081560542191010002678969571205700508165432836850329576933568274726218187090427972610990729447896106702838755970956076905108664167427458292124490238159492128575971060293401483294872759854584580151829195515722020766754054386663497089850983843752562241548801868031453460968544009863251019370699755258711400198865656620846033066825925788805769271620891193644838278518399864982827923805218377973019348708266916595990072096720636697253535 j.val
  caps := ![cap_adv330B0Span2p12_0_0,cap_adv330B0Span2p12_0_1,cap_adv330B0Span2p12_0_2,cap_adv330B0Span2p12_0_3,cap_adv330B0Span2p12_0_4,cap_adv330B0Span2p12_0_5,cap_adv330B0Span2p12_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p12_0_0 : ReplayLeaf 53 7 := (decodeReplayLeaf 12 8757524764671518206686575277938926960871670900902055290961827724624497775110608916291466012802666959464775275256932374390804686162071557598254364910456932009329757322902907221048459520 (-2075415647019669634323/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_1 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1397537450633681045261249926632570978226286669192530519270303380192606985347859442388974870430427033463024676931099744543120497043322065853820867061537546209367346911890966857247915894804720239631013942191941878424302962522013125148734845279170690 (-2016360840731243133/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_2 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1047931786914180831858244866505011202074640042242333347146885922259137904777998185076444258306983549318246074161102648814470599876919642431713773170730400291187809736740541839972818546170229351494772152731307326187824872555279517245426583422009600 (-513065794819500839739/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_3 : ReplayLeaf 53 7 := (decodeReplayLeaf 12 5461269797138699378567554390699337956683003935512465534551081880565291136047772428578638900355124127605506643180442734875407885418717866386450441795734973139535443042672198193116250370 (-997462937883142914003/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_4 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1458111282604774392840558998000368389869102057200418211567238963959952003743518375852373421657705433414656857224007908452151013396461838502893156720218512260931867618354312676882639718329066350759819677907853358211231855676972093174262145642299648 (-403145213828146043679/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_5 : ReplayLeaf 53 7 := (decodeReplayLeaf 13 69567719919678380391072666128568819689445593331708994765360624404502750893135861093059298586606005717906408988381868516049608693241289391903381248922162918532913144992761752982449840205868668698820737 (-396299495430103389717/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_6 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2462382733579074323779199006250245175430468220415545671690657295582949534300408983826943998447021333070343004062201185467012843633107604218864300562467563349448963476830283383174675139647396071017382492922058591308783024010055541516185348757160192 (-1016629668487221350151/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_7 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2144235277278814346207899856221317308830226624783211761225375264427183717602552225740552458127143571796366558531851986431792541832926723735093244978509511487069122608527415442455869861063148490534826581937127363352820039098414670991489453497680001 (-1013716115598986617569/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_8 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1036214913443698892129034821207906651575346125757378395408985101179602534910101808269998250629932645961786018071619227625999297082793365613506914633045174600026815352377119027306145160362504443903514345029277013552558538468985543425508976563888387 (-1026321493420196394873/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_9 : ReplayLeaf 53 7 := (decodeReplayLeaf 12 5461269797138699378567554390699337956683003935512465534551081880565291136047772428578639117291307463322936886424834767720544524755895918233997389542148267583726342638973556300575834371 (-997462937883142914003/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_10 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2336086893649937295956997040814419477506725982753462167930031567751444933977365324487097565202394142305856413203661183934954907224721889978456994106272245908551521312619654418227701353893487466370766328209010545780965443077176323029583816162443524 (-5086730141667003/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_11 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2226155350922479361532062399259785554953834140254067174505799125373553835304861851981036099842637019829279499326910754183338259241498710641077280586562205215146353874523372461364470980746777381889662275424904586926133376901565722518092921044107524 (-202740513762510909/50000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_12 : ReplayLeaf 53 7 := (decodeReplayLeaf 11 1682641113848024003324388852503492280288804820445249431368942024681733181753011078695242315692642787177776471453053614158341273076134636351785966544714975612136669217027 (-1000506943977682089003/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_13 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2447087272206509739079106285346994967550869578593290303041713360829467748063998579322878644502793885126185773132519404219266303381965199572407682394245966719049160650235988567241170786587777936266038675369650672498069722266845044894386452503801987 (-2049268180292735707491/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_14 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 2276025378772124707790293216587809949819849681108614271976079357939064270935865175803427569809928035307004989188243400378258857786522864732661362431014861085820072476623684530148053206208726631800945873333300276388194649322374740820726976012779780 (-51020349691090479/12500000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_15 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1127672696137932148472435706838016014954705510197320047138659402272530780011706865722175512096382203832314976323915325651458313891064029513238444804696500899461068198870339488375253823387152177878609005836258641210434987632470176866904222512349444 (-519440211134160677727/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p12_0_16 : ReplayLeaf 53 7 := (decodeReplayLeaf 16 1719729057687481812407251558966217573753846089557668447156413453912840853789864767822449784092507566482679547395212804621692995666589793050459904620338296550920323339600291909944805115322235550844046022323892955171047415163210674854664379866185988 (-1037384637450997270929/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p12_0 : ChartTree 53 7 :=
  .split 0 false
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p12_0_0)
          (.leaf leaf_adv330B0Span2p12_0_1))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p12_0_2)
          (.leaf leaf_adv330B0Span2p12_0_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p12_0_4)
          (.leaf leaf_adv330B0Span2p12_0_5))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p12_0_6)
          (.leaf leaf_adv330B0Span2p12_0_7))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p12_0_8)
          (.leaf leaf_adv330B0Span2p12_0_9))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p12_0_10)
          (.leaf leaf_adv330B0Span2p12_0_11)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p12_0_12)
          (.leaf leaf_adv330B0Span2p12_0_13))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p12_0_14)
          (.split 1 false
            (.leaf leaf_adv330B0Span2p12_0_15)
            (.leaf leaf_adv330B0Span2p12_0_16)))))

private theorem support_adv330B0Span2p12_0 : ∀ j, ((model_adv330B0Span2p12_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p12_0_0_valid : leaf_adv330B0Span2p12_0_0.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p12_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_1_valid : leaf_adv330B0Span2p12_0_1.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p12_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_2_valid : leaf_adv330B0Span2p12_0_2.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p12_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_3_valid : leaf_adv330B0Span2p12_0_3.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p12_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_4_valid : leaf_adv330B0Span2p12_0_4.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p12_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_5_valid : leaf_adv330B0Span2p12_0_5.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p12_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_6_valid : leaf_adv330B0Span2p12_0_6.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p12_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_7_valid : leaf_adv330B0Span2p12_0_7.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p12_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_8_valid : leaf_adv330B0Span2p12_0_8.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p12_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_9_valid : leaf_adv330B0Span2p12_0_9.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p12_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_10_valid : leaf_adv330B0Span2p12_0_10.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p12_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_11_valid : leaf_adv330B0Span2p12_0_11.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p12_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_12_valid : leaf_adv330B0Span2p12_0_12.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p12_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_13_valid : leaf_adv330B0Span2p12_0_13.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p12_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_14_valid : leaf_adv330B0Span2p12_0_14.Valid model_adv330B0Span2p12_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p12_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_15_valid : leaf_adv330B0Span2p12_0_15.Valid model_adv330B0Span2p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv330B0Span2p12_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p12_0_16_valid : leaf_adv330B0Span2p12_0_16.Valid model_adv330B0Span2p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 1 false true) leaf_adv330B0Span2p12_0_16 (by decide +kernel)

private theorem valid_adv330B0Span2p12_0 : tree_adv330B0Span2p12_0.Valid model_adv330B0Span2p12_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p12_0_0_valid,leaf_adv330B0Span2p12_0_1_valid⟩,⟨leaf_adv330B0Span2p12_0_2_valid,leaf_adv330B0Span2p12_0_3_valid⟩⟩,⟨⟨leaf_adv330B0Span2p12_0_4_valid,leaf_adv330B0Span2p12_0_5_valid⟩,⟨leaf_adv330B0Span2p12_0_6_valid,leaf_adv330B0Span2p12_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p12_0_8_valid,leaf_adv330B0Span2p12_0_9_valid⟩,⟨leaf_adv330B0Span2p12_0_10_valid,leaf_adv330B0Span2p12_0_11_valid⟩⟩,⟨⟨leaf_adv330B0Span2p12_0_12_valid,leaf_adv330B0Span2p12_0_13_valid⟩,⟨leaf_adv330B0Span2p12_0_14_valid,⟨leaf_adv330B0Span2p12_0_15_valid,leaf_adv330B0Span2p12_0_16_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p12_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p12_0.orders model_adv330B0Span2p12_0.signs := by
    simpa only [model_adv330B0Span2p12_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p12_0.orders model_adv330B0Span2p12_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p12_0.orders model_adv330B0Span2p12_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p12_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p12_0_0_valid
    · exact cap_adv330B0Span2p12_0_1_valid
    · exact cap_adv330B0Span2p12_0_2_valid
    · exact cap_adv330B0Span2p12_0_3_valid
    · exact cap_adv330B0Span2p12_0_4_valid
    · exact cap_adv330B0Span2p12_0_5_valid
    · exact cap_adv330B0Span2p12_0_6_valid
  have hExtra : model_adv330B0Span2p12_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p12_0.extra.bound := by
    simp only [model_adv330B0Span2p12_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p12_0.signs i (model_adv330B0Span2p12_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p12_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p12_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p12_0 valid_adv330B0Span2p12_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p12_0 p ha hb X h

#print axioms solution
