-- Prove2me | solution 1 for Hlawka330.advB0Span2p80
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:28:37.344885+00:00
-- url     : https://prove2.me/submissions/97e98dd1-6db3-4d92-ace3-f3c97e1f0df3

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
private def cap_adv330B0Span2p80_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_0_valid : cap_adv330B0Span2p80_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_1_valid : cap_adv330B0Span2p80_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_2_valid : cap_adv330B0Span2p80_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_3_valid : cap_adv330B0Span2p80_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_4_valid : cap_adv330B0Span2p80_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_5_valid : cap_adv330B0Span2p80_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_6_valid : cap_adv330B0Span2p80_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_7_valid : cap_adv330B0Span2p80_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_8_valid : cap_adv330B0Span2p80_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_9_valid : cap_adv330B0Span2p80_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p80_0_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p80_0_10_valid : cap_adv330B0Span2p80_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p80_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p80_0 : ChartReplay 64 56 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2149269471912789177975078610074686750022668128503708926462858993079642329374969977184522481359091540048294375240072942297419973040808339489305533831827039613275575104703135886286123183704475573692515526877713911944372441314053261858315896807170361134152569106293422294568839066213669724676373832885050158268507936794947002103166458737221365495844877747800582834253281458148070586085165457694866341600062609177384929261667907388565236696231170005216886674046835728703843174455640061958446529452161109012048259741593684402574902795828502284419911977136902445665659409111058926453553004584471570855887385881487141200521320009865772957433970792261824990384927869761737874620189348628900559932906805451673480625442734594207719868511290490348731891352877811269589591278600448701050239612271010603050922395189932990953742119911142078539864311717860711544701993650093628918799454421549609761726563052900822851823051788849859405214879859205746777081088716869349280513172113598485062014333616734893250460376790811074260858078373809834138311650049644150211365688075823619867157931537803112788886094110321100681296916426230499256753252869170005088579504349027975047579002984901842334516624351763684948090377997136486673284341070333198061760647925333202147822476110163164886311997035507590472348297491883025432361717437273864328341287005661197436791647977690453045498717455139277953393076646084548247780058101039678904553330075566615858514979742203786535538384592 j.val
  caps := ![cap_adv330B0Span2p80_0_0,cap_adv330B0Span2p80_0_1,cap_adv330B0Span2p80_0_2,cap_adv330B0Span2p80_0_3,cap_adv330B0Span2p80_0_4,cap_adv330B0Span2p80_0_5,cap_adv330B0Span2p80_0_6,cap_adv330B0Span2p80_0_7,cap_adv330B0Span2p80_0_8,cap_adv330B0Span2p80_0_9,cap_adv330B0Span2p80_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p80_0_0 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 423490910924781237807487868826125531794701827269115016309177029052416275925507344633256949320458259424504384116248656585715833104486244548161582674124280260137787197980293373757344979515335255037254058211138185802280846941549043608385131199000832 (-414464281751028566157/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_1 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 1565174328873387920817469938552067584948303404270368226225087747174124699605577433554190808777786638411955314083275782379005132784687736857988088188399839409137830247884810581916889453524753095918095660777879801050631021377798554324037733402148994 (-1038178176320200403391/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_2 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 1485464128981732228076984608250378777818873376050229544738988144996974235466857458715294721250857543144089998405923323963377429867856886420789337374503261732095765317881206216270259391032316872652996044767143300165111359093241736489681052162453762 (-2081777926795962632967/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_3 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2970058185549119326646266476455534387751060216457274818523948516982025505287766737522151669915782008207422540606323677382937378833929673243893182820294151683722262337492461324439325909908844083603368457145691556469210757968240781958972161439518850 (-2092602227476372694943/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_4 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3233178243446009148220263322135554500270615470277543443804202158272395950758060075733200085988361295885641173384727379993106713287480287464907093375111047136146960028787832580504578489598656143336250576137339596940743295905629163186844278202921090 (-82962371024343727671/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_5 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2329317921311034502047495632105958530291350306033307102697838558005361513179369108331823718443325885324432526924278779288713608017781421582620941573898235825780443018594725369789016994116417422947434044994014194036981472979849385863354550221131911 (-1046265641044002771/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_6 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3428316149055286366433194379989055012190870401589560205230458294569049722490791357763972280180026792516806736586113905132851344680253020783664300989770948907222006280192986185804615945493150432377626075442927272541239957772556964662580243009560706 (-206189594463161860857/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_7 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 1896832901512134320309187247534463940643602553189960244017518743155047590066255596804860907038453963997746961122376117151876006747518675112477461497620341287149812368555443848141073961385614862215012234511544318464872376023044686098129066466324610 (-1037018180205412884423/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_8 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2338462451932445140260880832095162543054170915342676817025618592463823149434306524776866731633193235879523332397478349272089686660273527274203008744272460139054623491390476014046582765623374779933168898868606650328996184701031610378320753764851842 (-1038964831827810944871/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_9 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2439468101980483546974812490292891506502224862254874562851963350873131132224677508245871257023467605784857649957783010677379084311390060520907025301170690060262189344103394750679759050542479226300967124342597312575310444315367731585005281886417024 (-2000012207978073985437/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_10 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 3439529066497459057379927236465388938696892934717872452508835410861727232765073071072492581507421354082385004833962717882207403108273990928861291444418676060300212052381676300511447084275271545549500931796894302101531501682428825276646324904992898 (-247596043013376780903/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_11 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 2521020939938643361851411298613322685401322717438913329385131278883535973507945217252197895289637940889401862462767427862196393689622858830030376415033215807254579532687850458856190998410673262408522088496492265796786035844262208295086879898775814 (-2047261872477284798751/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_0_12 : ReplayLeaf 56 11 := (decodeReplayLeaf 16 1604672911445973253096900853973709655342883698785890882036314002279283123385880415196382468806190440569016958314072766633509054126025273791935408025382231652570957112802467228442636200347800915798677628635575274559348317228136126391718558166057480 (-20971774235450029167/5000000000000000000:ℚ) true)

private def tree_adv330B0Span2p80_0 : ChartTree 56 11 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p80_0_0)
          (.leaf leaf_adv330B0Span2p80_0_1))
        (.leaf leaf_adv330B0Span2p80_0_2))
      (.leaf leaf_adv330B0Span2p80_0_3))
    (.split 1 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p80_0_4)
        (.leaf leaf_adv330B0Span2p80_0_5))
      (.split 2 true
        (.split 2 false
          (.leaf leaf_adv330B0Span2p80_0_6)
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv330B0Span2p80_0_7)
                (.leaf leaf_adv330B0Span2p80_0_8))
              (.leaf leaf_adv330B0Span2p80_0_9))
            (.leaf leaf_adv330B0Span2p80_0_10)))
        (.split 2 false
          (.leaf leaf_adv330B0Span2p80_0_11)
          (.leaf leaf_adv330B0Span2p80_0_12))))

private theorem support_adv330B0Span2p80_0 : ∀ j, ((model_adv330B0Span2p80_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p80_0_0_valid : leaf_adv330B0Span2p80_0_0.Valid model_adv330B0Span2p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p80_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_1_valid : leaf_adv330B0Span2p80_0_1.Valid model_adv330B0Span2p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p80_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_2_valid : leaf_adv330B0Span2p80_0_2.Valid model_adv330B0Span2p80_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p80_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_3_valid : leaf_adv330B0Span2p80_0_3.Valid model_adv330B0Span2p80_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p80_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_4_valid : leaf_adv330B0Span2p80_0_4.Valid model_adv330B0Span2p80_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_adv330B0Span2p80_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_5_valid : leaf_adv330B0Span2p80_0_5.Valid model_adv330B0Span2p80_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p80_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_6_valid : leaf_adv330B0Span2p80_0_6.Valid model_adv330B0Span2p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p80_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_7_valid : leaf_adv330B0Span2p80_0_7.Valid model_adv330B0Span2p80_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p80_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_8_valid : leaf_adv330B0Span2p80_0_8.Valid model_adv330B0Span2p80_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p80_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_9_valid : leaf_adv330B0Span2p80_0_9.Valid model_adv330B0Span2p80_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p80_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_10_valid : leaf_adv330B0Span2p80_0_10.Valid model_adv330B0Span2p80_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true) leaf_adv330B0Span2p80_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_11_valid : leaf_adv330B0Span2p80_0_11.Valid model_adv330B0Span2p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span2p80_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_0_12_valid : leaf_adv330B0Span2p80_0_12.Valid model_adv330B0Span2p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) leaf_adv330B0Span2p80_0_12 (by decide +kernel)

private theorem valid_adv330B0Span2p80_0 : tree_adv330B0Span2p80_0.Valid model_adv330B0Span2p80_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p80_0_0_valid,leaf_adv330B0Span2p80_0_1_valid⟩,leaf_adv330B0Span2p80_0_2_valid⟩,leaf_adv330B0Span2p80_0_3_valid⟩,⟨⟨leaf_adv330B0Span2p80_0_4_valid,leaf_adv330B0Span2p80_0_5_valid⟩,⟨⟨leaf_adv330B0Span2p80_0_6_valid,⟨⟨⟨leaf_adv330B0Span2p80_0_7_valid,leaf_adv330B0Span2p80_0_8_valid⟩,leaf_adv330B0Span2p80_0_9_valid⟩,leaf_adv330B0Span2p80_0_10_valid⟩⟩,⟨leaf_adv330B0Span2p80_0_11_valid,leaf_adv330B0Span2p80_0_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p80_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p80_0.orders model_adv330B0Span2p80_0.signs := by
    simpa only [model_adv330B0Span2p80_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p80_0.orders model_adv330B0Span2p80_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p80_0.orders model_adv330B0Span2p80_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p80_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p80_0_0_valid
    · exact cap_adv330B0Span2p80_0_1_valid
    · exact cap_adv330B0Span2p80_0_2_valid
    · exact cap_adv330B0Span2p80_0_3_valid
    · exact cap_adv330B0Span2p80_0_4_valid
    · exact cap_adv330B0Span2p80_0_5_valid
    · exact cap_adv330B0Span2p80_0_6_valid
    · exact cap_adv330B0Span2p80_0_7_valid
    · exact cap_adv330B0Span2p80_0_8_valid
    · exact cap_adv330B0Span2p80_0_9_valid
    · exact cap_adv330B0Span2p80_0_10_valid
  have hExtra : model_adv330B0Span2p80_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p80_0.extra.bound := by
    simp only [model_adv330B0Span2p80_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p80_0.signs i (model_adv330B0Span2p80_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p80_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p80_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p80_0 valid_adv330B0Span2p80_0
private def model_adv330B0Span2p80_1 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 238439952900703404625834728592399008441321265393060118682665517479684880645549006732695343651676002048319334114366089906202569133970909319931168459468976463275496024678161954992816164634254410502799815675236780777355023126792124053771610060720415736629987904392497874251554338662852026445929621942784586012294031360350999102416091089596282010864421602424838556713464442536942009406484030353417178953542666827912343007458333849640490622437172382934765942010345654452942192594157827057180814179472911972369767125003625306578745569317677956337740889154159716116571235579435740381444609559086692863451105904380142718555821952619936190462673229667386284448835018099498373777396564410814125544868156591625717703481229235272692499680545732612914022211822192568877302652033033961368233 j.val
  caps := ![cap_adv330B0Span2p80_0_0,cap_adv330B0Span2p80_0_3,cap_adv330B0Span2p80_0_6,cap_adv330B0Span2p80_0_1,cap_adv330B0Span2p80_0_5,cap_adv330B0Span2p80_0_4,cap_adv330B0Span2p80_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p80_1_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 799521186527703889666681895170075721840056087784078293045165135151499913239480093354568957563366664451880864295317590818548724493571840386763657045407759899342780951363956889918563280607014606993551358631520801249844452920139756269700783923429506 (-2055300424878442582143/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_1_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 1378212424789144587056235147107497541153861771906838751608916749271581668729194639375043528905009379933310735743999896734225491447420932984545932384764037842499469734980172463063602512768864020889816884924473254125649545150600927258217825667534978 (-40097859897700383/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_1_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3288137190513717268915861854351046645411387946969232529201439596334502005260948891151326629990219768485655985844947521250100338757587418218351755076378484597921532424152203143259116215048850022195949505048869429612159665313691943193179583537438850 (-2038226173749311463/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_1_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2946259989944308029362237666940390523109078718054652485026245243743917780164160687368916917382348379403725089744585183592473845042548804738639553297741535528228141680286139825338889285163876992313332004944660539005861800853035042414495714635133058 (-496816057547898957117/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_1_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3207311400551122764738148401417937857511330990045856450051568374479107966526921008234030536204379752328009676545325700593315275860571151470275275948806020959986551086218922617300429264135403769483863006780177905166857302702788649114743201826451586 (-404137273005019719/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_1_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3597556372202925975473659148059042601425720589935527348678773041413475892596457586992078968031960533067868883097408617242950637964725147140213553126113091914292179259916167061817651123829311076736744439706988406259985378704487109124398725344616578 (-1035886827297326970993/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p80_1 : ChartTree 30 7 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p80_1_0)
          (.leaf leaf_adv330B0Span2p80_1_1))
        (.leaf leaf_adv330B0Span2p80_1_2))
      (.leaf leaf_adv330B0Span2p80_1_3))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p80_1_4)
      (.leaf leaf_adv330B0Span2p80_1_5))

private theorem support_adv330B0Span2p80_1 : ∀ j, ((model_adv330B0Span2p80_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p80_1_0_valid : leaf_adv330B0Span2p80_1_0.Valid model_adv330B0Span2p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p80_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_1_1_valid : leaf_adv330B0Span2p80_1_1.Valid model_adv330B0Span2p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p80_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_1_2_valid : leaf_adv330B0Span2p80_1_2.Valid model_adv330B0Span2p80_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p80_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_1_3_valid : leaf_adv330B0Span2p80_1_3.Valid model_adv330B0Span2p80_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p80_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_1_4_valid : leaf_adv330B0Span2p80_1_4.Valid model_adv330B0Span2p80_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p80_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_1_5_valid : leaf_adv330B0Span2p80_1_5.Valid model_adv330B0Span2p80_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p80_1_5 (by decide +kernel)

private theorem valid_adv330B0Span2p80_1 : tree_adv330B0Span2p80_1.Valid model_adv330B0Span2p80_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p80_1_0_valid,leaf_adv330B0Span2p80_1_1_valid⟩,leaf_adv330B0Span2p80_1_2_valid⟩,leaf_adv330B0Span2p80_1_3_valid⟩,⟨leaf_adv330B0Span2p80_1_4_valid,leaf_adv330B0Span2p80_1_5_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p80_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p80_1.orders model_adv330B0Span2p80_1.signs := by
    simpa only [model_adv330B0Span2p80_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p80_1.orders model_adv330B0Span2p80_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p80_1.orders model_adv330B0Span2p80_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p80_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p80_0_0_valid
    · exact cap_adv330B0Span2p80_0_3_valid
    · exact cap_adv330B0Span2p80_0_6_valid
    · exact cap_adv330B0Span2p80_0_1_valid
    · exact cap_adv330B0Span2p80_0_5_valid
    · exact cap_adv330B0Span2p80_0_4_valid
    · exact cap_adv330B0Span2p80_0_8_valid
  have hExtra : model_adv330B0Span2p80_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p80_1.extra.bound := by
    simp only [model_adv330B0Span2p80_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p80_1.signs i (model_adv330B0Span2p80_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p80_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p80_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p80_1 valid_adv330B0Span2p80_1
private def model_adv330B0Span2p80_2 : ChartReplay 64 33 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 78381942575545237354113992022916261354624429519604335706209323256890789844472479784959510163349953918573060734758479609166237736689881594585154659706091549895951354407725533120385039605179446912183398513222196500636438119760208559428694065865897274267669576899657666430243436698598499748748626295958735951870249942669129691682947270161148545343672146259666743399758486223901782406684642262198613986334527668217675403686083233087392439767648083124788006043488348663438230396683395193826278633010135938396797531484674750924135819806156696846269117147646118495547492182925133547957261102684783320151543746958558527870920404848888831175748119131192650601029750513207111722723616913376588168098644905524297187338381629687768653175563047053910540723411893187811004052216424647522600882206580730236953598556654203587218015053901278752136116920293631265861440225 j.val
  caps := ![cap_adv330B0Span2p80_0_0,cap_adv330B0Span2p80_0_1,cap_adv330B0Span2p80_0_3,cap_adv330B0Span2p80_0_4,cap_adv330B0Span2p80_0_5,cap_adv330B0Span2p80_0_6,cap_adv330B0Span2p80_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p80_2_0 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 409358002240429710703215481009608095340605366380547744320448966158168905452018032813804987485055358269265493728509287114238936127357853706851917388907126971424012410628489753162058982419671335240189622850160477091545546912319685090056826932637826 (-128925196300617047799/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_1 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1727494924231031598950686283418986695520017181991640896827990725767822372252959785990415948781541767261065712752645581722678716030310196856272189634770594852852770444424408222759840252970534077702957590777973678971030408051252427585751577876349058 (-2059677769042081192491/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_2 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2095288248489494814391853969564485638069383320877208620760459696731588866605963914039827219548960563572458544509458693036107150822130291627160283485491829681178646100292788169691097537248016971299557090449284026125242217054383456895383218172391554 (-1029248114347111761/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_3 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2175771964102296476455241162287274189141654443682120705350454033353635318258019702991485102383440333619802317480079013440348325498900649830598746514592246691779092801784487140590341702375020905965748836490881774686136641037523747871813755076124931 (-2033505229386368435481/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_4 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2099166063539253444954313622194012603767576845684412081056249132275558272830187431316186180441285403649444729251024922998001691361047624664184916683821791945270921570022323065168477017028181313382264976310229955643534608213586855234234183065391234 (-411759843752076831/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_5 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2560606128558062249251204118928974757825615973515910371346712690825675460574216432519621065363380580609321083857769826904282436786479761061775589255033605678895355610183622783639715506550334105835292312892692425158191666440153281049184685438189698 (-412343815871953031187/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_6 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2996982559904901617475267721309469536716240161481902723333795339036928465799596570128217924862406090915714551401269031662815374601348211141026140059488061056958979584659474916908877152148575122429370371178848486174691167286083835917374482911703170 (-411336359532001416861/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_2_7 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2432343901591441472492179036994713671615577825508266160943582248782926553358581801992527184497800525937821567435908934291490863645437966251807072725117305785861502262879470812043332697485580246360483146652842232483512134272652388622472616628588674 (-419323896107554690647/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p80_2 : ChartTree 33 7 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p80_2_0)
          (.leaf leaf_adv330B0Span2p80_2_1))
        (.leaf leaf_adv330B0Span2p80_2_2))
      (.leaf leaf_adv330B0Span2p80_2_3))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p80_2_4)
      (.split 2 false
        (.leaf leaf_adv330B0Span2p80_2_5)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p80_2_6)
          (.leaf leaf_adv330B0Span2p80_2_7))))

private theorem support_adv330B0Span2p80_2 : ∀ j, ((model_adv330B0Span2p80_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p80_2_0_valid : leaf_adv330B0Span2p80_2_0.Valid model_adv330B0Span2p80_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p80_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_1_valid : leaf_adv330B0Span2p80_2_1.Valid model_adv330B0Span2p80_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p80_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_2_valid : leaf_adv330B0Span2p80_2_2.Valid model_adv330B0Span2p80_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p80_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_3_valid : leaf_adv330B0Span2p80_2_3.Valid model_adv330B0Span2p80_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p80_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_4_valid : leaf_adv330B0Span2p80_2_4.Valid model_adv330B0Span2p80_2 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p80_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_5_valid : leaf_adv330B0Span2p80_2_5.Valid model_adv330B0Span2p80_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv330B0Span2p80_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_6_valid : leaf_adv330B0Span2p80_2_6.Valid model_adv330B0Span2p80_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p80_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_2_7_valid : leaf_adv330B0Span2p80_2_7.Valid model_adv330B0Span2p80_2 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p80_2_7 (by decide +kernel)

private theorem valid_adv330B0Span2p80_2 : tree_adv330B0Span2p80_2.Valid model_adv330B0Span2p80_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p80_2_0_valid,leaf_adv330B0Span2p80_2_1_valid⟩,leaf_adv330B0Span2p80_2_2_valid⟩,leaf_adv330B0Span2p80_2_3_valid⟩,⟨leaf_adv330B0Span2p80_2_4_valid,⟨leaf_adv330B0Span2p80_2_5_valid,⟨leaf_adv330B0Span2p80_2_6_valid,leaf_adv330B0Span2p80_2_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p80_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p80_2.orders model_adv330B0Span2p80_2.signs := by
    simpa only [model_adv330B0Span2p80_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p80_2.orders model_adv330B0Span2p80_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p80_2.orders model_adv330B0Span2p80_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p80_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p80_0_0_valid
    · exact cap_adv330B0Span2p80_0_1_valid
    · exact cap_adv330B0Span2p80_0_3_valid
    · exact cap_adv330B0Span2p80_0_4_valid
    · exact cap_adv330B0Span2p80_0_5_valid
    · exact cap_adv330B0Span2p80_0_6_valid
    · exact cap_adv330B0Span2p80_0_8_valid
  have hExtra : model_adv330B0Span2p80_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p80_2.extra.bound := by
    simp only [model_adv330B0Span2p80_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p80_2.signs i (model_adv330B0Span2p80_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p80_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p80_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p80_2 valid_adv330B0Span2p80_2
private def model_adv330B0Span2p80_3 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2636600772743547454392280526098241535188871233775533513029880376420133960902207512809495299475506762729532366427719598170567596823361433427144539557570276850120337459279555769982158555955048561856013752705584037132102754143765280284494805241901556216654875036172167873630546511573164146661079164567788768223962928198965270297633156593881596221626902338246476219758679374697838068969754861991190787404702113274615217498798606605323490013365836722420282671906886203020012066780400653325512783480183176226166723901455312022649197756885168255152794 j.val
  caps := ![cap_adv330B0Span2p80_0_0,cap_adv330B0Span2p80_0_6,cap_adv330B0Span2p80_0_1,cap_adv330B0Span2p80_0_4,cap_adv330B0Span2p80_0_3,cap_adv330B0Span2p80_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p80_3_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 422900348849637731030518638361742428364282733416910723521587171122454766011196075170625284764178960094770816247010922164080405871306932717524900168447488408244894466783551255006639645765052708328661175503102083264179286317725920024383710524768512 (-2048791458939536972781/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_3_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3065506670693705164803334263452937376356703761811310395505365377533509055999649751988890595425819848104096140654925661661065315856927711541842543076254199156732152222452570846292556651535760456074770460039909614871484196931888437369989370655645825 (-1998137706004882731267/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_3_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3383745760098554420708193562161585233277871997566617018483658983017901141607920118336330296556887188339771915224547496872659292232576949656719737820442286613890620727767231535266383048282353527557436752315400694845829082113117256875246376083935491 (-1948643653848965323413/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_3_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3380628567538909248787552630623242347683492415266536363097114856552257261814922081856369539627871896746163012335812715690501001503071136581512911800109945234879336452194229526584827173204614149257256934209083125958095752145896019579243643059212418 (-495380207602134532203/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p80_3_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3552275657380572440690921242257763003594871374365608012120390525502568737739017381169515416680066772886302877915179582943128280807404982184252322499853311946888702783891682071040232600526015322524809491755041125523331608870384972301521619002155138 (-2076332842440562077117/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p80_3 : ChartTree 21 6 :=
  .split 1 false
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p80_3_0)
          (.leaf leaf_adv330B0Span2p80_3_1))
        (.leaf leaf_adv330B0Span2p80_3_2))
      (.leaf leaf_adv330B0Span2p80_3_3))
    (.leaf leaf_adv330B0Span2p80_3_4)

private theorem support_adv330B0Span2p80_3 : ∀ j, ((model_adv330B0Span2p80_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p80_3_0_valid : leaf_adv330B0Span2p80_3_0.Valid model_adv330B0Span2p80_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p80_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_3_1_valid : leaf_adv330B0Span2p80_3_1.Valid model_adv330B0Span2p80_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p80_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_3_2_valid : leaf_adv330B0Span2p80_3_2.Valid model_adv330B0Span2p80_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p80_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_3_3_valid : leaf_adv330B0Span2p80_3_3.Valid model_adv330B0Span2p80_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p80_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p80_3_4_valid : leaf_adv330B0Span2p80_3_4.Valid model_adv330B0Span2p80_3 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p80_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p80_3_4 (by decide +kernel)

private theorem valid_adv330B0Span2p80_3 : tree_adv330B0Span2p80_3.Valid model_adv330B0Span2p80_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p80_3_0_valid,leaf_adv330B0Span2p80_3_1_valid⟩,leaf_adv330B0Span2p80_3_2_valid⟩,leaf_adv330B0Span2p80_3_3_valid⟩,leaf_adv330B0Span2p80_3_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p80_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p80_3.orders model_adv330B0Span2p80_3.signs := by
    simpa only [model_adv330B0Span2p80_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p80_3.orders model_adv330B0Span2p80_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p80_3.orders model_adv330B0Span2p80_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p80_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p80_0_0_valid
    · exact cap_adv330B0Span2p80_0_6_valid
    · exact cap_adv330B0Span2p80_0_1_valid
    · exact cap_adv330B0Span2p80_0_4_valid
    · exact cap_adv330B0Span2p80_0_3_valid
    · exact cap_adv330B0Span2p80_0_7_valid
  have hExtra : model_adv330B0Span2p80_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p80_3.extra.bound := by
    simp only [model_adv330B0Span2p80_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p80_3.signs i (model_adv330B0Span2p80_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p80_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p80_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p80_3 valid_adv330B0Span2p80_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p80_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p80_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p80_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p80_3 p ha hb X h

#print axioms solution
