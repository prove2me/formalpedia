-- Prove2me | solution 1 for Hlawka330.advB0Span2p113
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:35:21.509169+00:00
-- url     : https://prove2.me/submissions/841a7171-c042-45a4-90b4-3c9aac1e1d4a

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
private def cap_adv330B0Span2p113_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_0_valid : cap_adv330B0Span2p113_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_1_valid : cap_adv330B0Span2p113_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_2_valid : cap_adv330B0Span2p113_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_3_valid : cap_adv330B0Span2p113_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_4_valid : cap_adv330B0Span2p113_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_5_valid : cap_adv330B0Span2p113_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_0_6_valid : cap_adv330B0Span2p113_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p113_0 : ChartReplay 64 23 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 14691174770201205373193988354886854427500743345328943183103080677438856056101665993532694144404558263753293847999549257467232869053215037516462558547586759414035175548320796195606571332973793364851308789123018865507259718579836501716878593165211562313526514749550054746573391075769180138002670141731153282842564653567006214876349932678570533446062408638689134117784368526005222915508443578499505993027086453777820575292126763424319860034335883148630963175830755599955659838206167147330239452494006652596167871841918218103427927387340767976120979640516207231330395267102697700443181011275141391163 j.val
  caps := ![cap_adv330B0Span2p113_0_0,cap_adv330B0Span2p113_0_1,cap_adv330B0Span2p113_0_2,cap_adv330B0Span2p113_0_3,cap_adv330B0Span2p113_0_4,cap_adv330B0Span2p113_0_5,cap_adv330B0Span2p113_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p113_0_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3641977225726614324084091148022888391500658631597233713978965860815722733392609526218468892588628115386605087502145876816813751601929755657277337878498758315325403893733754096020251976500065704446625904382178498636870771514555402613387585673920768 (-1048677466458382431/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3018050099411723205079302263614544588783968908766738915208525475068342034521744957115843040856010551221752630468636460765028995289575118699165736407264367645366821294228616918915274526473489453617565074710707916521107482753176173378441269926981888 (-184173853171788626901/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3308397483523258363967710298338294625586616835674344294319415544030870524336300055751569087715602653770835710166539138777855408670131273330579164569929077338078049881232001453977164913646941705648741771731466281406682607470467312058787996457140480 (-952625915194713573837/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3204309465662826644764118474386157202712031962177366057957768371663145542099056137657109442717452093146870297368964474454784146736916961496244889552138057895505957331309653289997100324720938232571174737536018096726435360180681846957679037346783362 (-1845309280725269583/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_4 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3509756750786137968809799216719476985090402689000899486138221355511759384740927192903962217976332767955687461715882707924557679466756132869098569531256493113909116189134627468193416688904616556133710341376598082865742255175860145451407784492040452 (-2021211323533444887933/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_5 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3367831058979398621139455192925217876045191261112435496900709073348378503637792292710095588167340226223317760438421318436324495750486385218512099966422759316221963755948404131117474313318843170190152673040869906680361101230630227290063683209814144 (-38789572626244737/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_0_6 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3473640831097807110529391398389330507883744223886207830858907759349812186040797199160020877350651766080387734922946704968414290713539118369370263928813745566871375550075206859070277617190756790769743052138887291241270428219843221272688928011817094 (-80016509741273133/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p113_0 : ChartTree 23 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B0Span2p113_0_0)
              (.leaf leaf_adv330B0Span2p113_0_1))
            (.leaf leaf_adv330B0Span2p113_0_2))
          (.leaf leaf_adv330B0Span2p113_0_3))
        (.leaf leaf_adv330B0Span2p113_0_4))
      (.leaf leaf_adv330B0Span2p113_0_5))
    (.leaf leaf_adv330B0Span2p113_0_6)

private theorem support_adv330B0Span2p113_0 : ∀ j, ((model_adv330B0Span2p113_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p113_0_0_valid : leaf_adv330B0Span2p113_0_0.Valid model_adv330B0Span2p113_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p113_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_1_valid : leaf_adv330B0Span2p113_0_1.Valid model_adv330B0Span2p113_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p113_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_2_valid : leaf_adv330B0Span2p113_0_2.Valid model_adv330B0Span2p113_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p113_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_3_valid : leaf_adv330B0Span2p113_0_3.Valid model_adv330B0Span2p113_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p113_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_4_valid : leaf_adv330B0Span2p113_0_4.Valid model_adv330B0Span2p113_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p113_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_5_valid : leaf_adv330B0Span2p113_0_5.Valid model_adv330B0Span2p113_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p113_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_0_6_valid : leaf_adv330B0Span2p113_0_6.Valid model_adv330B0Span2p113_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p113_0_6 (by decide +kernel)

private theorem valid_adv330B0Span2p113_0 : tree_adv330B0Span2p113_0.Valid model_adv330B0Span2p113_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p113_0_0_valid,leaf_adv330B0Span2p113_0_1_valid⟩,leaf_adv330B0Span2p113_0_2_valid⟩,leaf_adv330B0Span2p113_0_3_valid⟩,leaf_adv330B0Span2p113_0_4_valid⟩,leaf_adv330B0Span2p113_0_5_valid⟩,leaf_adv330B0Span2p113_0_6_valid⟩

theorem middlePrimal_replay_adv330B0Span2p113_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p113_0.orders model_adv330B0Span2p113_0.signs := by
    simpa only [model_adv330B0Span2p113_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p113_0.orders model_adv330B0Span2p113_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p113_0.orders model_adv330B0Span2p113_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p113_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p113_0_0_valid
    · exact cap_adv330B0Span2p113_0_1_valid
    · exact cap_adv330B0Span2p113_0_2_valid
    · exact cap_adv330B0Span2p113_0_3_valid
    · exact cap_adv330B0Span2p113_0_4_valid
    · exact cap_adv330B0Span2p113_0_5_valid
    · exact cap_adv330B0Span2p113_0_6_valid
  have hExtra : model_adv330B0Span2p113_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p113_0.extra.bound := by
    simp only [model_adv330B0Span2p113_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p113_0.signs i (model_adv330B0Span2p113_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p113_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p113_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p113_0 valid_adv330B0Span2p113_0
private def cap_adv330B0Span2p113_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_1_1_valid : cap_adv330B0Span2p113_1_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_1_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_1_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_1_2_valid : cap_adv330B0Span2p113_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_1_3_valid : cap_adv330B0Span2p113_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p113_1 : ChartReplay 64 29 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3308870099976401883026888168598109040408093174112268143908548123299423782456963211903299186970670456026893351367853070438008668372365030680448894274264530653511331838216012852845365182566509131690617109292960888839350493075537670122021228127424417109346766999442950969607593685124983612606564728254233526948846910722316233014622453357397268595224414023635879239383612195426519562055765026092639101297075850252870212679153585854202162035644224103982874949675586106517434612493083081250004857942476408242578538485580603793712271899841078892137108694217599587102400105073681023223414662122887087930398319650182452558058776667283499343439908305439889144694141061440556644651380070415687977857051452248972234736460860691327366883076930927058297504420396763 j.val
  caps := ![cap_adv330B0Span2p113_0_0,cap_adv330B0Span2p113_1_1,cap_adv330B0Span2p113_1_2,cap_adv330B0Span2p113_1_3,cap_adv330B0Span2p113_0_1,cap_adv330B0Span2p113_0_2,cap_adv330B0Span2p113_0_4,cap_adv330B0Span2p113_0_5,cap_adv330B0Span2p113_0_6,cap_adv330B0Span2p113_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p113_1_0 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3639547073075937121970172964796908463291555536181226099874099808501070612006324330934979440475333622168263905676058524013652959736269893326052612187288822107147060069836115672260463811974926564131723410328433020484202259659567474955778776298062080 (-104797771116352137/25000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_1 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3604629546653397719293638152549212004273638175163805528017275927593016784085695162647142942777073412979716691084869690046189652845529805501840874646944095245154361234901737069607169646621816477587764851054693727175000486756450608431478932519420160 (-259480874105956440057/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_2 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3446260088457342799059469922383766473352330094645550118515229078376477766300419825974385536585044671442526778169500804666157758159382941814778056717966743896499390675620717644692031246583571388132923089869596744795246224121728509842715506737578240 (-992322346211484669/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_3 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3199526988592431415516960254807276624054705328132430400626837119082614375707963467543980115561169861217141292753761342490522033472615184154782512422206733552893395746005199128259872358234413875963304857770276364833825724393284953586321937372799106 (-368511015420001098057/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_4 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3342954312040069286678807079672415093987007861772891337343220144009642861899729760898537862251506595977110682095372761326396460852375828788814467871133816037701126388905659886443596642118702047705837056402161307877761445207534874254973097882480768 (-481288138488622689/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_5 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3339325531701219267660977459931129891604111745141751664897780018215678743664988401760649497085379337504969585315298637058738321817486780015389020032437950782624738515984658658462806800935171397988940712358791542835888562823147783637253718117884032 (-384612557131856034981/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_6 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3556600724289030598511336964544852226377774043536901579701091374746610003055502089929900517452090627942216861856593874370407486827112946700971800072662904598645297599487798364365685825982178315055293662386636628816386902290696310442417587574792326 (-2048188019699851671/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_7 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3394422397270576344993267057352642572125094340905586053083683185870725746421551700096408602428591076139398698820484912439789074715974265031145852729790162814819896331705534733654707937457669136438613424248590331018625509217447252496213970098405510 (-1954792221432679164471/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_1_8 : ReplayLeaf 29 10 := (decodeReplayLeaf 16 3461103609523561230429074257555055048062322602722294790167376547091196953241532194905309981534143484324496065948655716640802184793533559152490266506244467621668031771441834183917905392491712398985888761681082841810233511686353065633006306512855168 (-398638556447380659/100000000000000000:ℚ) true)

private def tree_adv330B0Span2p113_1 : ChartTree 29 10 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p113_1_0)
                  (.leaf leaf_adv330B0Span2p113_1_1))
                (.leaf leaf_adv330B0Span2p113_1_2))
              (.leaf leaf_adv330B0Span2p113_1_3))
            (.leaf leaf_adv330B0Span2p113_1_4))
          (.leaf leaf_adv330B0Span2p113_1_5))
        (.leaf leaf_adv330B0Span2p113_1_6))
      (.leaf leaf_adv330B0Span2p113_1_7))
    (.leaf leaf_adv330B0Span2p113_1_8)

private theorem support_adv330B0Span2p113_1 : ∀ j, ((model_adv330B0Span2p113_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p113_1_0_valid : leaf_adv330B0Span2p113_1_0.Valid model_adv330B0Span2p113_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p113_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_1_valid : leaf_adv330B0Span2p113_1_1.Valid model_adv330B0Span2p113_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p113_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_2_valid : leaf_adv330B0Span2p113_1_2.Valid model_adv330B0Span2p113_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p113_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_3_valid : leaf_adv330B0Span2p113_1_3.Valid model_adv330B0Span2p113_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p113_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_4_valid : leaf_adv330B0Span2p113_1_4.Valid model_adv330B0Span2p113_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p113_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_5_valid : leaf_adv330B0Span2p113_1_5.Valid model_adv330B0Span2p113_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p113_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_6_valid : leaf_adv330B0Span2p113_1_6.Valid model_adv330B0Span2p113_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p113_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_7_valid : leaf_adv330B0Span2p113_1_7.Valid model_adv330B0Span2p113_1 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p113_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_1_8_valid : leaf_adv330B0Span2p113_1_8.Valid model_adv330B0Span2p113_1 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv330B0Span2p113_1_8 (by decide +kernel)

private theorem valid_adv330B0Span2p113_1 : tree_adv330B0Span2p113_1.Valid model_adv330B0Span2p113_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p113_1_0_valid,leaf_adv330B0Span2p113_1_1_valid⟩,leaf_adv330B0Span2p113_1_2_valid⟩,leaf_adv330B0Span2p113_1_3_valid⟩,leaf_adv330B0Span2p113_1_4_valid⟩,leaf_adv330B0Span2p113_1_5_valid⟩,leaf_adv330B0Span2p113_1_6_valid⟩,leaf_adv330B0Span2p113_1_7_valid⟩,leaf_adv330B0Span2p113_1_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p113_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p113_1.orders model_adv330B0Span2p113_1.signs := by
    simpa only [model_adv330B0Span2p113_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p113_1.orders model_adv330B0Span2p113_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p113_1.orders model_adv330B0Span2p113_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p113_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p113_0_0_valid
    · exact cap_adv330B0Span2p113_1_1_valid
    · exact cap_adv330B0Span2p113_1_2_valid
    · exact cap_adv330B0Span2p113_1_3_valid
    · exact cap_adv330B0Span2p113_0_1_valid
    · exact cap_adv330B0Span2p113_0_2_valid
    · exact cap_adv330B0Span2p113_0_4_valid
    · exact cap_adv330B0Span2p113_0_5_valid
    · exact cap_adv330B0Span2p113_0_6_valid
    · exact cap_adv330B0Span2p113_0_3_valid
  have hExtra : model_adv330B0Span2p113_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p113_1.extra.bound := by
    simp only [model_adv330B0Span2p113_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p113_1.signs i (model_adv330B0Span2p113_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p113_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p113_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p113_1 valid_adv330B0Span2p113_1
private def cap_adv330B0Span2p113_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_1_valid : cap_adv330B0Span2p113_2_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_2_valid : cap_adv330B0Span2p113_2_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_2_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_3_valid : cap_adv330B0Span2p113_2_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_4_valid : cap_adv330B0Span2p113_2_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_7_valid : cap_adv330B0Span2p113_2_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p113_2_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p113_2_12_valid : cap_adv330B0Span2p113_2_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p113_2_12) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p113_2 : ChartReplay 64 69 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 10992887386661633596036089323149662225245008468060962131970010855531648839368883201167726713237996483384261970946466195047880143194111752372480213183469369185581660877343437324456504699086608646845690321374028008071118605453255127960032967769964437626148182441630137415381792862145444124557885326217161872615328369363032476740715090260297992291552210643988712551265566312235784876002397120114766580662598190110243692314771794458030324585639545539373816512817091937945731053550956922378044391628010501565879748456066495688703480597374441027370804712195802898962765863120801663421714113100386405727345821242608303291602195291106689077936743318138305517697618732091164110284236577957083501554187061541517733370627608344745647202720851382485972511771754105057852091431885450072892118692397738241639658493201434824631447353956800398783321076687861318812627134363769378924231243046701732315154824982114106036995718731226572891240583349097799115296504058214854937354826240972282643226304899540649773354493962295181171671887480383100979071384863760031149868812191960905280040254530636252675085546913003960291678216408775599973675347132989458912700960255217244001413907055250510399647737307727968356292076539085484599634557302836234098962844727021413482794839361008947896259204759181381684962092067662682744360040054212996695066897744661472869971043006806069051605324673674157981295890525981535301428497984787345893793653833401524160554034702741063723458009600035931676468007338457092507915811145341280051408344237942210400517107644410392031220039052223345990758438301457369774688188182081749621112617893293632848681888771333189381026369443489730682350520787007271976570629787799906575529447141416406724604973009348221246628590228628385032218980052763458821945344506082138905832195527513212275881 j.val
  caps := ![cap_adv330B0Span2p113_0_0,cap_adv330B0Span2p113_2_1,cap_adv330B0Span2p113_2_2,cap_adv330B0Span2p113_2_3,cap_adv330B0Span2p113_2_4,cap_adv330B0Span2p113_1_1,cap_adv330B0Span2p113_1_2,cap_adv330B0Span2p113_2_7,cap_adv330B0Span2p113_1_3,cap_adv330B0Span2p113_0_5,cap_adv330B0Span2p113_0_6,cap_adv330B0Span2p113_0_3,cap_adv330B0Span2p113_2_12]
  extra := asRow 0 0

private def leaf_adv330B0Span2p113_2_0 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3642007726683258165698184064744666592341388197819073568173578806644077710217397650035980033978233444821896200620437605192444148641777818606834533118270902856949296964477230458751379080416595045807176734683012490561585287212600358775468129716412546 (-1048686225187165461/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_1 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3636766615245151805836403864120355871995668498831182804077290408496362285688728887058029543286604073189821175351602359566858876906006392074199524638272371731054672486703072877061730531946589488446881005293078542488668516963176777108393062380269698 (-130897137625415007/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_2 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3610960644028897493274147694558408575855568834639841575739519610949288169605921821309492416116015565947772818189278418733476252336713718579029165913818490378061536010608208541548579032782736725386247604807914427152170928206007872736544726199427200 (-1039746509868898443/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_3 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3631684702651630927422095472496296040934268855035134062260067600666531104246851418636340566585814099236725020105635059069352437034440311960106752370534230482256370410434905519107202004528080424370204766368719541191322148557733702019325212489859200 (-522856906076275881/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_4 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3609924965943427768450666365914130479790893997105716412461495697381568742615517023823030769984552199854995160388201264767322194842080216374344101755106500927336536080171707973591638421716725925375510592711418097874739945562418935411337165388624002 (-519724135590832629/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_5 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3619538263188855579486879747123422186737856074175269965450851172714886826810693775218458764467218959774743967649816225261488636497737818476045563536646147909371221732451915936457762764911007476299969743402274503296177023071779586916021080726372482 (-416886538262159231721/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_6 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3570047608894737324259820352876774686067754751899208050772806439579652217417179086671629890383147557968145287245259539256866927034859845741149925566626455249457961988999023627003394702113383920786567383670931651735782965529322691584374074446811264 (-1027965916201425021/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_7 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3604957451472520164880865890859132675704603941066984025449905886640877105961411498172615822852748558524638900253530977765196704535971505691287712329883426600129543096534019486737511620177274520378903733414752145584311451716834760378488985894039680 (-2076035846063643/500000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_8 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3402908148903562562263202861772604981589659571005210607739750133659242195945074331934908739420548222060344487131124795951535986142215610943731239116153747986794900344358300509623909526300277051014805553794603802437955428568948521737128142237413504 (-1959678973901151033/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_9 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3080162080821508235410067985785860072841693537581352302742370516642437600775846556541759852081907947016575792909935515710137466000870970401251331694297092733875155020138670642031529274501165901707524373338252845401256875469879458308741083072897154 (-1773814806361120137/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_10 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3557972954774840636752978490408661319728251532156151002805836774577856890902027921957257439830372912934871095206913481080998156514726981834370043088138348308339284865809107028523518142660764957401355754572011648496584545780722928567468247939440770 (-256122282263722113/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_11 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3586753407413719557560383291048090918693203403435962273553161781494812634092857771331880606961229004938256462069860096257870017372820471282243332508392639192856765457771595669018729096745388904497567921756844535088407834103113263464517031835652226 (-41311048476974073/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_12 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3617426351945760809502427398289017850575275486238559512814752481698170725152742003853850774805737536623078849141435566602928245956236825344042218120077186505351734643942369987966576722685727282450054902249351726992489461232558572515640408635293826 (-260402058330758727/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p113_2_13 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3586386432197528415691324102812528716155944677459248792702610554471171216728003303742776342220664587696552107307720640957107547372018489641554464175925432173636697866142990473854363776861826743022894589009181994207825687605564620999234333802983552 (-1032670536251926479771/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p113_2 : ChartTree 69 13 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.split 2 false
                      (.split 1 true
                        (.split 2 true
                          (.split 1 false
                            (.leaf leaf_adv330B0Span2p113_2_0)
                            (.leaf leaf_adv330B0Span2p113_2_1))
                          (.leaf leaf_adv330B0Span2p113_2_2))
                        (.leaf leaf_adv330B0Span2p113_2_3))
                      (.leaf leaf_adv330B0Span2p113_2_4))
                    (.leaf leaf_adv330B0Span2p113_2_5))
                  (.leaf leaf_adv330B0Span2p113_2_6))
                (.leaf leaf_adv330B0Span2p113_2_7))
              (.leaf leaf_adv330B0Span2p113_2_8))
            (.leaf leaf_adv330B0Span2p113_2_9))
          (.leaf leaf_adv330B0Span2p113_2_10))
        (.leaf leaf_adv330B0Span2p113_2_11))
      (.leaf leaf_adv330B0Span2p113_2_12))
    (.leaf leaf_adv330B0Span2p113_2_13)

private theorem support_adv330B0Span2p113_2 : ∀ j, ((model_adv330B0Span2p113_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p113_2_0_valid : leaf_adv330B0Span2p113_2_0.Valid model_adv330B0Span2p113_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p113_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_1_valid : leaf_adv330B0Span2p113_2_1.Valid model_adv330B0Span2p113_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p113_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_2_valid : leaf_adv330B0Span2p113_2_2.Valid model_adv330B0Span2p113_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p113_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_3_valid : leaf_adv330B0Span2p113_2_3.Valid model_adv330B0Span2p113_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p113_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_4_valid : leaf_adv330B0Span2p113_2_4.Valid model_adv330B0Span2p113_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p113_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_5_valid : leaf_adv330B0Span2p113_2_5.Valid model_adv330B0Span2p113_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p113_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_6_valid : leaf_adv330B0Span2p113_2_6.Valid model_adv330B0Span2p113_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p113_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_7_valid : leaf_adv330B0Span2p113_2_7.Valid model_adv330B0Span2p113_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p113_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_8_valid : leaf_adv330B0Span2p113_2_8.Valid model_adv330B0Span2p113_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p113_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_9_valid : leaf_adv330B0Span2p113_2_9.Valid model_adv330B0Span2p113_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p113_2_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_10_valid : leaf_adv330B0Span2p113_2_10.Valid model_adv330B0Span2p113_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p113_2_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_11_valid : leaf_adv330B0Span2p113_2_11.Valid model_adv330B0Span2p113_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p113_2_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_12_valid : leaf_adv330B0Span2p113_2_12.Valid model_adv330B0Span2p113_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p113_2_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p113_2_13_valid : leaf_adv330B0Span2p113_2_13.Valid model_adv330B0Span2p113_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p113_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p113_2_13 (by decide +kernel)

private theorem valid_adv330B0Span2p113_2 : tree_adv330B0Span2p113_2.Valid model_adv330B0Span2p113_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p113_2_0_valid,leaf_adv330B0Span2p113_2_1_valid⟩,leaf_adv330B0Span2p113_2_2_valid⟩,leaf_adv330B0Span2p113_2_3_valid⟩,leaf_adv330B0Span2p113_2_4_valid⟩,leaf_adv330B0Span2p113_2_5_valid⟩,leaf_adv330B0Span2p113_2_6_valid⟩,leaf_adv330B0Span2p113_2_7_valid⟩,leaf_adv330B0Span2p113_2_8_valid⟩,leaf_adv330B0Span2p113_2_9_valid⟩,leaf_adv330B0Span2p113_2_10_valid⟩,leaf_adv330B0Span2p113_2_11_valid⟩,leaf_adv330B0Span2p113_2_12_valid⟩,leaf_adv330B0Span2p113_2_13_valid⟩

theorem middlePrimal_replay_adv330B0Span2p113_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p113_2.orders model_adv330B0Span2p113_2.signs := by
    simpa only [model_adv330B0Span2p113_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p113_2.orders model_adv330B0Span2p113_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p113_2.orders model_adv330B0Span2p113_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p113_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p113_0_0_valid
    · exact cap_adv330B0Span2p113_2_1_valid
    · exact cap_adv330B0Span2p113_2_2_valid
    · exact cap_adv330B0Span2p113_2_3_valid
    · exact cap_adv330B0Span2p113_2_4_valid
    · exact cap_adv330B0Span2p113_1_1_valid
    · exact cap_adv330B0Span2p113_1_2_valid
    · exact cap_adv330B0Span2p113_2_7_valid
    · exact cap_adv330B0Span2p113_1_3_valid
    · exact cap_adv330B0Span2p113_0_5_valid
    · exact cap_adv330B0Span2p113_0_6_valid
    · exact cap_adv330B0Span2p113_0_3_valid
    · exact cap_adv330B0Span2p113_2_12_valid
  have hExtra : model_adv330B0Span2p113_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p113_2.extra.bound := by
    simp only [model_adv330B0Span2p113_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p113_2.signs i (model_adv330B0Span2p113_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p113_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p113_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p113_2 valid_adv330B0Span2p113_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p113_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p113_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p113_2 p ha hb X h

#print axioms solution
