-- Prove2me | solution 1 for Hlawka330.advB0Span2p32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:00:20.103903+00:00
-- url     : https://prove2.me/submissions/a35c5433-7e40-478f-ba4f-2709604cadbd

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
private def cap_adv330B0Span2p32_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_0_valid : cap_adv330B0Span2p32_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_1_valid : cap_adv330B0Span2p32_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_2_valid : cap_adv330B0Span2p32_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_3_valid : cap_adv330B0Span2p32_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1761571684321/2000000000000:ℚ),(5958049/20000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_4_valid : cap_adv330B0Span2p32_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3578257317303/5000000000000:ℚ),(25904081/50000000:ℚ),(4778831/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_5_valid : cap_adv330B0Span2p32_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_6_valid : cap_adv330B0Span2p32_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_7_valid : cap_adv330B0Span2p32_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_8_valid : cap_adv330B0Span2p32_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_9_valid : cap_adv330B0Span2p32_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p32_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p32_0_10_valid : cap_adv330B0Span2p32_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p32_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p32_0 : ChartReplay 64 52 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 26337538461187527689874790933337457024281784104248078047946100194648461033473599841698181220732432912816865336704496791790425330391538019381085983300088536701348283811082627347374124709793530533729924544217085915063074255644227259764280713042102981354598362674597681845620320859019804619424098721667008870491541684019349660369100874526742306905713859549496771956152113741970715994100355381441250922277147391606008520516731027990384495736726841865604494304504829903063636668250032068038826321058039164819131370819505866881510913407220796342166733783932662705712958959564097235964716651378488643911399863708823402108420916458509539369809723377085449881558452045594686541135814203425904666770880492277774206541265739107941312052358105606232296867393930189123714103139270306053964110711003960630561557962180509285294790073848960285227969573850998483143320548694915022891455525982503673320849039428474943632603670476296724089776414303168052329527059048361413153258388725571212254064563577457579637386111683491810541584978552866310291808953052128394292370117097693902068210190419968109381578266099759042777029039735288702165934151977282034813033396168969165895143965918786214837006316581236225871044319215314987920863910726252230542669436779652854073443793172909206055566787496961694724735865264365427009401799790042973914694937312446784821639637019595 j.val
  caps := ![cap_adv330B0Span2p32_0_0,cap_adv330B0Span2p32_0_1,cap_adv330B0Span2p32_0_2,cap_adv330B0Span2p32_0_3,cap_adv330B0Span2p32_0_4,cap_adv330B0Span2p32_0_5,cap_adv330B0Span2p32_0_6,cap_adv330B0Span2p32_0_7,cap_adv330B0Span2p32_0_8,cap_adv330B0Span2p32_0_9,cap_adv330B0Span2p32_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p32_0_0 : ReplayLeaf 52 11 := (decodeReplayLeaf 15 38931467287040152954050266174593649117588117991567356130048003660982280589507519662553923075855500671163976316706789493389887596823618605648214733450067654043096015067595082715084841078519938249526094579858481633069754245713715456 (-2085289007005361642907/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_1 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 3501902454910558770908531469297994785049751733330726138606961404490735429046510169795243602993691347269358890217506379843648585484569459357426181808794383186708211494456355677889226599052835126446011225524272901020515326354003793153561844347904130 (-2087762327617554771/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_2 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 3375320749909542509960257237128919757775156802347668392063888830642075189254730321302604721153496138660832944103527124287117843142463542597407014970344505842323543014046775114372552414908932316348713940988465700438789781673245627097034965463687298 (-2069346809008139841/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_3 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 2298600332338610445451236830496097109718483628213037216436986099974535515452481804756809818492320912696120178103426302961196349690254292714779380838304721323873200117687349446590888119882017427272581886662485495963685649583499840271099806057558275 (-1042093662741357793449/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_4 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 1263225302915789874491651281647236786679373543499083959935715943997701968513018230458850413248181576755253952475399457179612933708049486086801405150469275957416303779367553500240496275341323668191366087366738071695131048409280938040625637532827778 (-2086087088312928100017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_5 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 3002254979754525206276330563092689656171215501984098684033823353232195696822253459826413095361748152841877285878274049994573875135402065974525886001267528227122276425249923953888434681946860918786760033941050684520965086657028850640641311047676166 (-419360569082429119041/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_6 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 3558505406146079458988493927953660480533465265767627843648492020695846353866167302235872617147362499937199530334162092123363084040426170115113376838460288948442243679218507418977836869262953480648970212150615706549087867871443450318332186617073794 (-512321224820412581169/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_7 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 3425988881783555233373150338460967485345776260108498681285438122218130666157474286390378636941248274343099239760022980045936273348782592843541071080884439689710814495608819675969913560595225516139839656140261019050188327781453911601276916876013698 (-1039719126228128771883/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_8 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 464451664037226665018733605665378813489131866471022229222489710458519121307360126711860152079681102779224687805268168165329382372409186322123520829347737059073992802716744884576479154072964704229523289025643399270309403830072253636420204786786434 (-416060261170980519411/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_9 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 1765958219422118280615509851971296675923508529548161522080213030931297678261449302594019838607451460599234237669690166046144220657594595375522617005063093538712919057874640351794954097534303106291604634603286783777730805047318346417187715652182146 (-1036726389263440053201/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_10 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 581368264446302566237608378522924003077819606063169186927498837656041580449217874593744568502120148075214063604907037174973962606472408447568663183761975013914369403947541796071459732796361675869256141586012789250426935671944827620191479962919042 (-1040649878792028316443/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_0_11 : ReplayLeaf 52 11 := (decodeReplayLeaf 16 834954025440635053127913809783126984292444364903029364086021670824308214250731313334517188903947522062544378425430066419027839312888577204536519480273292882675624937528066981147177800439591413459860421157466768506711614971742242902253983409897738 (-521694525230957904861/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p32_0 : ChartTree 52 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_0_0)
          (.leaf leaf_adv330B0Span2p32_0_1))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_0_2)
          (.split 0 true
            (.split 1 false
              (.leaf leaf_adv330B0Span2p32_0_3)
              (.leaf leaf_adv330B0Span2p32_0_4))
            (.leaf leaf_adv330B0Span2p32_0_5))))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p32_0_6)
        (.leaf leaf_adv330B0Span2p32_0_7)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p32_0_8)
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_0_9)
          (.leaf leaf_adv330B0Span2p32_0_10)))
      (.leaf leaf_adv330B0Span2p32_0_11))

private theorem support_adv330B0Span2p32_0 : ∀ j, ((model_adv330B0Span2p32_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p32_0_0_valid : leaf_adv330B0Span2p32_0_0.Valid model_adv330B0Span2p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p32_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_1_valid : leaf_adv330B0Span2p32_0_1.Valid model_adv330B0Span2p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p32_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_2_valid : leaf_adv330B0Span2p32_0_2.Valid model_adv330B0Span2p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p32_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_3_valid : leaf_adv330B0Span2p32_0_3.Valid model_adv330B0Span2p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p32_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_4_valid : leaf_adv330B0Span2p32_0_4.Valid model_adv330B0Span2p32_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p32_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_5_valid : leaf_adv330B0Span2p32_0_5.Valid model_adv330B0Span2p32_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p32_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_6_valid : leaf_adv330B0Span2p32_0_6.Valid model_adv330B0Span2p32_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p32_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_7_valid : leaf_adv330B0Span2p32_0_7.Valid model_adv330B0Span2p32_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv330B0Span2p32_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_8_valid : leaf_adv330B0Span2p32_0_8.Valid model_adv330B0Span2p32_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p32_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_9_valid : leaf_adv330B0Span2p32_0_9.Valid model_adv330B0Span2p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p32_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_10_valid : leaf_adv330B0Span2p32_0_10.Valid model_adv330B0Span2p32_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p32_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_0_11_valid : leaf_adv330B0Span2p32_0_11.Valid model_adv330B0Span2p32_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p32_0_11 (by decide +kernel)

private theorem valid_adv330B0Span2p32_0 : tree_adv330B0Span2p32_0.Valid model_adv330B0Span2p32_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p32_0_0_valid,leaf_adv330B0Span2p32_0_1_valid⟩,⟨leaf_adv330B0Span2p32_0_2_valid,⟨⟨leaf_adv330B0Span2p32_0_3_valid,leaf_adv330B0Span2p32_0_4_valid⟩,leaf_adv330B0Span2p32_0_5_valid⟩⟩⟩,⟨leaf_adv330B0Span2p32_0_6_valid,leaf_adv330B0Span2p32_0_7_valid⟩⟩,⟨⟨leaf_adv330B0Span2p32_0_8_valid,⟨leaf_adv330B0Span2p32_0_9_valid,leaf_adv330B0Span2p32_0_10_valid⟩⟩,leaf_adv330B0Span2p32_0_11_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p32_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p32_0.orders model_adv330B0Span2p32_0.signs := by
    simpa only [model_adv330B0Span2p32_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p32_0.orders model_adv330B0Span2p32_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p32_0.orders model_adv330B0Span2p32_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p32_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p32_0_0_valid
    · exact cap_adv330B0Span2p32_0_1_valid
    · exact cap_adv330B0Span2p32_0_2_valid
    · exact cap_adv330B0Span2p32_0_3_valid
    · exact cap_adv330B0Span2p32_0_4_valid
    · exact cap_adv330B0Span2p32_0_5_valid
    · exact cap_adv330B0Span2p32_0_6_valid
    · exact cap_adv330B0Span2p32_0_7_valid
    · exact cap_adv330B0Span2p32_0_8_valid
    · exact cap_adv330B0Span2p32_0_9_valid
    · exact cap_adv330B0Span2p32_0_10_valid
  have hExtra : model_adv330B0Span2p32_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p32_0.extra.bound := by
    simp only [model_adv330B0Span2p32_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p32_0.signs i (model_adv330B0Span2p32_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p32_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p32_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p32_0 valid_adv330B0Span2p32_0
private def model_adv330B0Span2p32_1 : ChartReplay 64 55 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 21492338807680363255881980975322262601784088241192751932124167512264364769223029509405335978747547274142587384748413507545315439975501250621265682005551614237966754494292025830550096195110516631167027582506284718928772275262382909272408932598343470716398725193411519804082231193426956452534853861930409242060504183817675247664788430400180707416615090774392172668911161818417240610090166456698569315549269644353107375758049714330367666668762331496276803901831911309680050122151627417124482788545251692210114707259483895302073978642681708445525081646088139422669020685891895405050979763137625095087706027907285296512751941483532295210279495793534911538153824894056291955519942036496629744130870404331188603240907982425036457030640970652816168671039320357313431146574081470117593235048251627526549767487663329223760776211540612537335577001291675701871236567407868322842001037841553882866404314992575478541415167704972089810990599370279695282709395096729697170467375014535382170498990432460218865403485981496427073279859483911978408056611957557768864720399330033943857739717932952889102451529672812432179172595160113661589064889076277143783989892955814599662573290224945207908113739204945363145565134181210729564231362824295990987891613939251764976393586659003735238506066377104294713503442519078285179503936620652774485044152250331332160299423273825813379040497495544343372873715077358142569317683775934960231159911975627511769 j.val
  caps := ![cap_adv330B0Span2p32_0_0,cap_adv330B0Span2p32_0_2,cap_adv330B0Span2p32_0_3,cap_adv330B0Span2p32_0_4,cap_adv330B0Span2p32_0_5,cap_adv330B0Span2p32_0_6,cap_adv330B0Span2p32_0_7,cap_adv330B0Span2p32_0_8,cap_adv330B0Span2p32_0_9,cap_adv330B0Span2p32_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p32_1_0 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3119515165235413848542122080488139249912438648589066866526748143434668226223277936965180250589292493935670854435509410102169039635204006665965996120891808208548876883884790236938434570149913310757404457127150695048423221887862514507741436032110848 (-26108422453709276913/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_1 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3552672117723084029392678493329528175618805826946647044489481733353309350303034287177446066383611694783508276969927144859935733410145441564106812017984622600904860829421170553424297719314860691671362242753935147089626016190175017552643855812821122 (-41902453807523367/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_2 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3354495212442158221869928328198239942294032898173702431771172408294220079304462341460162466183912438397834562103341977003604248034184270406352180740839539872042898815423675723151198984022435719844098213791527835624451255069247821522387777595015424 (-2066350042332652317/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_3 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2274012289586679834155857937620089014995918560962277856251719060827684676285176755255078492608010214556778314960047464388793037534831715049992150768027400369475480521557047138071038242079082401136617870381469651705787923952567387431877685812281602 (-2084028685240110152283/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_4 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2268983200169993941807064104434614448395423950143874175203214880124784519423933856064121499823792069470742759218770408321863424104263379765946748052560312754118706133133213376670750214702290730436349066868586246665603947355553204940526058708828290 (-2082652941049022209911/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_5 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3097396449718953125467904360416258705407237508944636417599111922433857278115806374175628480449332579423838447282536136693878682080213001545799336026542079419451460390413965600952607150419820901347932537111197068852746344868400209983636703080546565 (-1048387810712831078223/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_6 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3557891141363381779754783573248166370147496457755437255656983329967994309507042874741374133433174642277834502506666948779364943087555121481949160676374648668286101310435571225131911917715184191601089601854585042323814200663345567324511985415712898 (-409786233963765708099/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_7 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 3421583668467245701977217609776550922247637151402628888899719729608521082587212247594355080389713196798017233310946688505218990988226069556797956986738448624190516513303197804538010455384547968643483358443062361693499934596329707663266003212320898 (-1039769465903064397173/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_8 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 489348675489167920088933313626836438512635052653729377433689400721710309728105121038200945262711894791390306229606253157680411742421227779747431124532848580335830464873138714137212370291873217117224122600428163917104377192726674121694854392512642 (-520180931386614186123/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_9 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 2660752308011406288957980190515352324460716328478333169730858604878312235791937928629608334675565188590383907907557013204505610647866859527658420433250955021179023591304347732823514983881583968526032783782418567692815461491604495315495118115020930 (-16310773863859316247/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_10 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 722856315712021215179232830554058437414233069170423097310511738621671609074747647846579439694865360440720368106447709963144286928610907385207171846567308338724354429374994360606439299697695167276138005403535982043450092427511122364704605590462594 (-260007288358690749879/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p32_1_11 : ReplayLeaf 55 10 := (decodeReplayLeaf 16 1529756987884626811383337259300705841666875208596810372094214882832195422113749752809157450463591633048151937744913691175051106881877341531903541144232379642224307896402718250683167936601980472243295833170154910432565148028859131856998381807218953 (-417334070385770966277/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p32_1 : ChartTree 55 10 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_1_0)
          (.leaf leaf_adv330B0Span2p32_1_1))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_1_2)
          (.split 0 true
            (.split 1 false
              (.leaf leaf_adv330B0Span2p32_1_3)
              (.leaf leaf_adv330B0Span2p32_1_4))
            (.leaf leaf_adv330B0Span2p32_1_5))))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p32_1_6)
        (.leaf leaf_adv330B0Span2p32_1_7)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p32_1_8)
        (.split 0 false
          (.leaf leaf_adv330B0Span2p32_1_9)
          (.leaf leaf_adv330B0Span2p32_1_10)))
      (.leaf leaf_adv330B0Span2p32_1_11))

private theorem support_adv330B0Span2p32_1 : ∀ j, ((model_adv330B0Span2p32_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p32_1_0_valid : leaf_adv330B0Span2p32_1_0.Valid model_adv330B0Span2p32_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p32_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_1_valid : leaf_adv330B0Span2p32_1_1.Valid model_adv330B0Span2p32_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p32_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_2_valid : leaf_adv330B0Span2p32_1_2.Valid model_adv330B0Span2p32_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p32_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_3_valid : leaf_adv330B0Span2p32_1_3.Valid model_adv330B0Span2p32_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p32_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_4_valid : leaf_adv330B0Span2p32_1_4.Valid model_adv330B0Span2p32_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p32_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_5_valid : leaf_adv330B0Span2p32_1_5.Valid model_adv330B0Span2p32_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p32_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_6_valid : leaf_adv330B0Span2p32_1_6.Valid model_adv330B0Span2p32_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p32_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_7_valid : leaf_adv330B0Span2p32_1_7.Valid model_adv330B0Span2p32_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv330B0Span2p32_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_8_valid : leaf_adv330B0Span2p32_1_8.Valid model_adv330B0Span2p32_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p32_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_9_valid : leaf_adv330B0Span2p32_1_9.Valid model_adv330B0Span2p32_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p32_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_10_valid : leaf_adv330B0Span2p32_1_10.Valid model_adv330B0Span2p32_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p32_1_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p32_1_11_valid : leaf_adv330B0Span2p32_1_11.Valid model_adv330B0Span2p32_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p32_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p32_1_11 (by decide +kernel)

private theorem valid_adv330B0Span2p32_1 : tree_adv330B0Span2p32_1.Valid model_adv330B0Span2p32_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p32_1_0_valid,leaf_adv330B0Span2p32_1_1_valid⟩,⟨leaf_adv330B0Span2p32_1_2_valid,⟨⟨leaf_adv330B0Span2p32_1_3_valid,leaf_adv330B0Span2p32_1_4_valid⟩,leaf_adv330B0Span2p32_1_5_valid⟩⟩⟩,⟨leaf_adv330B0Span2p32_1_6_valid,leaf_adv330B0Span2p32_1_7_valid⟩⟩,⟨⟨leaf_adv330B0Span2p32_1_8_valid,⟨leaf_adv330B0Span2p32_1_9_valid,leaf_adv330B0Span2p32_1_10_valid⟩⟩,leaf_adv330B0Span2p32_1_11_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p32_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p32_1.orders model_adv330B0Span2p32_1.signs := by
    simpa only [model_adv330B0Span2p32_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p32_1.orders model_adv330B0Span2p32_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p32_1.orders model_adv330B0Span2p32_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p32_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p32_0_0_valid
    · exact cap_adv330B0Span2p32_0_2_valid
    · exact cap_adv330B0Span2p32_0_3_valid
    · exact cap_adv330B0Span2p32_0_4_valid
    · exact cap_adv330B0Span2p32_0_5_valid
    · exact cap_adv330B0Span2p32_0_6_valid
    · exact cap_adv330B0Span2p32_0_7_valid
    · exact cap_adv330B0Span2p32_0_8_valid
    · exact cap_adv330B0Span2p32_0_9_valid
    · exact cap_adv330B0Span2p32_0_10_valid
  have hExtra : model_adv330B0Span2p32_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p32_1.extra.bound := by
    simp only [model_adv330B0Span2p32_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p32_1.signs i (model_adv330B0Span2p32_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p32_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p32_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p32_1 valid_adv330B0Span2p32_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p32_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p32_1 p ha hb X h

#print axioms solution
