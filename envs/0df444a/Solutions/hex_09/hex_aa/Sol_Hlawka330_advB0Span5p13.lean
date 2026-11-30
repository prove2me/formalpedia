-- Prove2me | solution 1 for Hlawka330.advB0Span5p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:30:28.243457+00:00
-- url     : https://prove2.me/submissions/f780418d-969c-4fa2-ab07-25dc5bb4180d

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B0Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span5N128 : supportGridAdverse375BLower330B0Span5N128.Valid (67/47:ℚ) (67/47:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_adv330B0Span5p13_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_0_valid : cap_adv330B0Span5p13_0_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_1_valid : cap_adv330B0Span5p13_0_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(10414113/100000000:ℚ),(1185547/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_2_valid : cap_adv330B0Span5p13_0_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_2) (p:=(133/40:ℚ)) (caps:=![⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(580393/10000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_3_valid : cap_adv330B0Span5p13_0_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9769490883947/10000000000000:ℚ),(5765699/100000000:ℚ),(10414113/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_4_valid : cap_adv330B0Span5p13_0_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_4) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(40553311/100000000:ℚ),(1089299/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_5_valid : cap_adv330B0Span5p13_0_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_5) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265504297/5000000000000:ℚ),(690427/3125000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_6_valid : cap_adv330B0Span5p13_0_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23178621/100000000:ℚ),(23178621/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_7_valid : cap_adv330B0Span5p13_0_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000023509/10000000000000:ℚ),(23178621/100000000:ℚ),(580393/10000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_8_valid : cap_adv330B0Span5p13_0_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_8) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4131265491347/5000000000000:ℚ),(1089299/20000000:ℚ),(40553311/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_9_valid : cap_adv330B0Span5p13_0_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_9) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span5p13_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3344218941347/5000000000000:ℚ),(19370417/50000000:ℚ),(19370417/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span5p13_0_10_valid : cap_adv330B0Span5p13_0_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span5p13_0_10) (p:=(133/40:ℚ)) (caps:=![⟨(498936491473/5000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(498936491473/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(498936491473/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span5p13_0 : ChartReplay 128 80 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span5N128 (by decide) (67/47:ℚ) 4557601095647099934963175463903974867167462897387853943661096325640597254169204727920554892237986842572542533024677206826211301435984600210732925332541012448921710028758317073747619582719683775206976701535288018329517477107711277153009436613599962263931630024347560919179474028163914356782544082461698932170254422810508165454923208003313872149393304449295462072118974690398194691764891442351170071283773355318805844587471949658050290800909845338473659529965195909457412514887337920929310134525854089411220136412238671834834928661401687287664159348302754691505195236254853406165667363709742625316847892292728369641345833468756136264367330597845748748503599559508154193238082421702711830947146576807052953677827392738813146760029924230162698100869236802572398057839216473169406955632410425594979562071993863361745325031219493720553285455529574098145578412799953031617838604446695584232247789108927518968932034344867315257395766481654026617960695223068236836776110333283241691720104154503525123481976312301136088372326899310027341329763804534242779652342442833775600210265245959183895111108050431540720116485347241157209584330845096198674195005451293173087287070276924916388718060620614958248710870997907441470219931835253396721827870274705242714865444829042153746902149538851309027124710842789303298814093912605826561103450200735898433230626321771398368861399416605108752458729031464972686692326341977817319469219577819351203384273180512402449549865575796095002755738139566224342294936604794869490688135519224170347973040872967443773936403341905052719056457833016037311688597962375137011980644568836725562160585524125197351282318119890529289354516335346323644311769552076746681909664558360660903333740811154205578447544656341099732233731118299255145346473471321431979973995473298074220702237618626968881501736795839862596861054517266732470912059382079942416247802144333793313574027860685822938862707821033035090741556126481352682250661326035495782095912303022882207748328362219464560565509411096259880340338310132875835450520483919858225082762995009492681924494580722264276 j.val
  caps := ![cap_adv330B0Span5p13_0_0,cap_adv330B0Span5p13_0_1,cap_adv330B0Span5p13_0_2,cap_adv330B0Span5p13_0_3,cap_adv330B0Span5p13_0_4,cap_adv330B0Span5p13_0_5,cap_adv330B0Span5p13_0_6,cap_adv330B0Span5p13_0_7,cap_adv330B0Span5p13_0_8,cap_adv330B0Span5p13_0_9,cap_adv330B0Span5p13_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span5p13_0_0 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3687855300873200523828681851431904081309643438856676926826386795283099103726890882926708074169411811726003506547912594414035705341074364132879215441738592961254518514739292416179961034215140927399601435280697251422385385695645039569295723591651458 (-1553541673039431180794217/365750000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_1 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3669816133890024533907559387867829572185635364553453643904564975397989140357660090036327382678558764724401536307876994755027731789695411734934778438283881163338941526881150685605660146472862367561475256671624769908669434540835284019685805152985216 (-61837700075045907459/14630000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_2 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3685320830262353641479889350672275103787266688381188048317694222317010450320574371703445191768237123118378704154631737244511498788736194806931635877720208052559060292134234011422361890485281455086550863840135010250482113538045070595611918793224322 (-310494800618319919132683/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_3 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3578679770329001651115355825460898415788186252585161565698433619876627280974221545063906325422727334303546201945204256240374712593389942634376920366878274887644755201593529104323098064789383892132810162035024378569481501267431858376229713026736258 (-301510101833675003262453/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_4 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3659946560886764679781691318521268636833508411462758101529670333410077745898418177235620170355396616626232154777624691230694863443600352207250414265933834705825227423176431540844220424168719188873317867169906181696395179933913569064189990064316546 (-616713960617249960057589/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_5 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3367793811867527240787447230221052492023823025739650240864989534216083236657349074273440165293469756279445203777345555697850593024201923299383995871895138876626964081269842308651241089932843672010831752687985881088674201208054311131291005028024450 (-113497035117173021187981/29260000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_6 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3025117491443427842254186883088118507994267524257499355399358098493434783735978939775724090105049768920659125950107574706249397713357604007786378294528332331382032990700668438619848382694549119108786676356227140320072430309905871525050351831154818 (-254871501461005275888039/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_7 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3664174602975837950753699908942421769975924209222523339457544714878570886785952072943052165667566022285510958721289816306043152921516039162264281022549899265309055492126809402316703322473324600257503268880149478250023569636998260236432655416336514 (-61742638528200379581/14630000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_8 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3653999030622743188014035561619679435434957129321299347336106864782421742227053683840001502681542276953912205734153252822582094460906459441797828429047114114289767271349498473845206145881096858559802275236709139427505541100206682363163929776402562 (-307855886509962530467803/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_9 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3637257547807773244920114680181961429134438507024217564884774414147340491436872855011786617469281473204077456002962156563828084608521414812870107962174115199024190200731123804347754034302667376475191277919653786123303581757873865069269904102834306 (-620527021202560833825861/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_10 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3652166055967780616901155746972680563843350888417845196980052663097085895425323653823593943986518846166139488134035852776728423651472035936265794695061610349018568013016535064029265610846132365112353365902798588355639593803345177037178265329586306 (-307701453298267912848039/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_11 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3667390435264613675217569763879766318605731217980018741815020682558393966712992696196792882716085027334614542796725885408974318467249518062847714861894065946394383046113994477304683458056199705146860227320644368293249811869281546904932386828652801 (-308984133194107068694533/73150000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_12 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3542192629774666400901872266422793429655891944306039146603707932250681246205777474619705489520593791214912648220628771932894599765212082709764765566668888462708428932687378076668784161638144418816271489999263992577736551721598587676717510428332162 (-596872005984514956254247/146300000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_13 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2021504637129031720850004299151765311613037253740542853078483707981383612133883185430628551427721993638941280569311386918204773857399705998964907430341723418867830195974805218617519615795965405343375366007789447555691589050416508476853854639960194 (-3057647381909062283876361/731500000000000000000000:ℚ) true)
private def leaf_adv330B0Span5p13_0_14 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3552531802903747795851948434877452102246254359586185575498396187820309716225577722381902185116645659880226379929229921115103636533088432319939597649951802587637623214546602672007605993381513142491128367493420139732336760827955343793174513330536578 (-598614187378040247878691/146300000000000000000000:ℚ) true)

private def tree_adv330B0Span5p13_0 : ChartTree 80 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv330B0Span5p13_0_0)
                      (.leaf leaf_adv330B0Span5p13_0_1))
                    (.leaf leaf_adv330B0Span5p13_0_2))
                  (.leaf leaf_adv330B0Span5p13_0_3))
                (.leaf leaf_adv330B0Span5p13_0_4))
              (.leaf leaf_adv330B0Span5p13_0_5))
            (.leaf leaf_adv330B0Span5p13_0_6))
          (.leaf leaf_adv330B0Span5p13_0_7))
        (.split 0 false
          (.leaf leaf_adv330B0Span5p13_0_8)
          (.leaf leaf_adv330B0Span5p13_0_9)))
      (.leaf leaf_adv330B0Span5p13_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span5p13_0_11)
        (.split 1 false
          (.leaf leaf_adv330B0Span5p13_0_12)
          (.leaf leaf_adv330B0Span5p13_0_13)))
      (.leaf leaf_adv330B0Span5p13_0_14))

private theorem support_adv330B0Span5p13_0 : ∀ j, ((model_adv330B0Span5p13_0.support j).witness).Valid supportGridAdverse375BLower330B0Span5N128 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span5p13_0_0_valid : leaf_adv330B0Span5p13_0_0.Valid model_adv330B0Span5p13_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span5p13_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_1_valid : leaf_adv330B0Span5p13_0_1.Valid model_adv330B0Span5p13_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span5p13_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_2_valid : leaf_adv330B0Span5p13_0_2.Valid model_adv330B0Span5p13_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span5p13_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_3_valid : leaf_adv330B0Span5p13_0_3.Valid model_adv330B0Span5p13_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span5p13_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_4_valid : leaf_adv330B0Span5p13_0_4.Valid model_adv330B0Span5p13_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span5p13_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_5_valid : leaf_adv330B0Span5p13_0_5.Valid model_adv330B0Span5p13_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span5p13_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_6_valid : leaf_adv330B0Span5p13_0_6.Valid model_adv330B0Span5p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span5p13_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_7_valid : leaf_adv330B0Span5p13_0_7.Valid model_adv330B0Span5p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span5p13_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_8_valid : leaf_adv330B0Span5p13_0_8.Valid model_adv330B0Span5p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span5p13_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_9_valid : leaf_adv330B0Span5p13_0_9.Valid model_adv330B0Span5p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span5p13_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_10_valid : leaf_adv330B0Span5p13_0_10.Valid model_adv330B0Span5p13_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span5p13_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_11_valid : leaf_adv330B0Span5p13_0_11.Valid model_adv330B0Span5p13_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span5p13_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_12_valid : leaf_adv330B0Span5p13_0_12.Valid model_adv330B0Span5p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span5p13_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_13_valid : leaf_adv330B0Span5p13_0_13.Valid model_adv330B0Span5p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span5p13_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span5p13_0_14_valid : leaf_adv330B0Span5p13_0_14.Valid model_adv330B0Span5p13_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span5p13_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span5p13_0_14 (by decide +kernel)

private theorem valid_adv330B0Span5p13_0 : tree_adv330B0Span5p13_0.Valid model_adv330B0Span5p13_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span5p13_0_0_valid,leaf_adv330B0Span5p13_0_1_valid⟩,leaf_adv330B0Span5p13_0_2_valid⟩,leaf_adv330B0Span5p13_0_3_valid⟩,leaf_adv330B0Span5p13_0_4_valid⟩,leaf_adv330B0Span5p13_0_5_valid⟩,leaf_adv330B0Span5p13_0_6_valid⟩,leaf_adv330B0Span5p13_0_7_valid⟩,⟨leaf_adv330B0Span5p13_0_8_valid,leaf_adv330B0Span5p13_0_9_valid⟩⟩,leaf_adv330B0Span5p13_0_10_valid⟩,⟨⟨leaf_adv330B0Span5p13_0_11_valid,⟨leaf_adv330B0Span5p13_0_12_valid,leaf_adv330B0Span5p13_0_13_valid⟩⟩,leaf_adv330B0Span5p13_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span5p13_0 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span5p13_0.orders model_adv330B0Span5p13_0.signs := by
    simpa only [model_adv330B0Span5p13_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span5p13_0.orders model_adv330B0Span5p13_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span5p13_0.orders model_adv330B0Span5p13_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span5p13_0.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span5p13_0_0_valid
    · exact cap_adv330B0Span5p13_0_1_valid
    · exact cap_adv330B0Span5p13_0_2_valid
    · exact cap_adv330B0Span5p13_0_3_valid
    · exact cap_adv330B0Span5p13_0_4_valid
    · exact cap_adv330B0Span5p13_0_5_valid
    · exact cap_adv330B0Span5p13_0_6_valid
    · exact cap_adv330B0Span5p13_0_7_valid
    · exact cap_adv330B0Span5p13_0_8_valid
    · exact cap_adv330B0Span5p13_0_9_valid
    · exact cap_adv330B0Span5p13_0_10_valid
  have hExtra : model_adv330B0Span5p13_0.extra.eval (chartPoint p X)≤model_adv330B0Span5p13_0.extra.bound := by
    simp only [model_adv330B0Span5p13_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span5p13_0.signs i (model_adv330B0Span5p13_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span5p13_0 p (133/40 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span5N128,support_adv330B0Span5p13_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span5p13_0 valid_adv330B0Span5p13_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span5p13_0 p ha hb X h

#print axioms solution
