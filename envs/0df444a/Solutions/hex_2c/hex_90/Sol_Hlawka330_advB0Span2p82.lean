-- Prove2me | solution 1 for Hlawka330.advB0Span2p82
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:30:34.189113+00:00
-- url     : https://prove2.me/submissions/a2955483-0951-40c4-9eb3-af0ec2f628a8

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
private def cap_adv330B0Span2p82_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_0_valid : cap_adv330B0Span2p82_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_1_valid : cap_adv330B0Span2p82_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_2_valid : cap_adv330B0Span2p82_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_3_valid : cap_adv330B0Span2p82_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_4_valid : cap_adv330B0Span2p82_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_5_valid : cap_adv330B0Span2p82_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_6_valid : cap_adv330B0Span2p82_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_7_valid : cap_adv330B0Span2p82_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_8_valid : cap_adv330B0Span2p82_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_9_valid : cap_adv330B0Span2p82_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p82_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p82_0_10_valid : cap_adv330B0Span2p82_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p82_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p82_0 : ChartReplay 64 110 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3992333078413448274987275426375427215562325818574409760414169182075516699118225081455236206322961309357955661679652051093939744384458774259590478964210423494070069470641907843051989495150832058641070229474384814960861007970960004352063774010381234842668019032769358989835092169044424370437453980670116265598803795906462066163326066063679812747009125563034444800148758120991401388828669352364349492417332808215287621359205166291894241573410585555623149578484138228883311213335708154266314200708587641205790752380080514133578909389081846140047045841605433000571325175790397929712260577135598031206144068870816750279698953074838311411830703708621395749172566694432006726557315806272553830787696536777921574741354046171547260913768420742047229824660052407987065998548990694832158192134601863067530585602666704296228610763018542425338247000829541937156498572880633862989956053156178035506046105204533402342541132327664462202651733791639907023412773702234449371480350079372168608094460300719526800239996722614355554383856070391767894960040938321778095260330732723688085377163817336747123522414082243751135732957109897825296578747656732845164589510005719461498082824861446275633570153100290301943762246512785751390800409092848269467775548440874944772899622737050708039066197486750463475373851962781833306628542244344776381172861861614952860135511591841874321691711548599932037584216883699333656895988686348824465711976385542340924499003570725604115282035218220389188789084364910406797828445667357870925554035932216881427840828998593279270138210378819695332922392970620732567455359549214425541300424175749637108933483841141371139024792344774505343396016464412803779158280928708644414674301871964497147431035488130522822185904608950570890292262651222157031178972127384655444934639477081114276554763447064888694972876654182687671608375964375778646028351557113550105267133792587073925481360217669709438552331655788470758848442160146638468701952241880221719818881649987565287550285774551940582104361355921888064371481456068171262601281502723734316384794250010018039490230363951886780173493464611218908149988136229365739423790162644882258797507512506498188368119757438110981723140444168989951499777401409425080240758103071319255906660094032670682546022619752331614521803874899479794171155720145418278669059393417736534142707675353717184612907345958036965104636308342433934645344280840916100124673001250495825769376155912319204708984575428661561272298875823522946056062244946878250083899534758435590460592139723324886663967206317485293213266142081253736191649401148414746046510441926892048019760543908479942035079983124553913649232342158904600663908954462128673569595914469462760641845980145929140089542539171980626744229609857501471533207488580536324569914593307090556760144554993441499264096405010455025007219986550801863532291776627022273555654963622260907177 j.val
  caps := ![cap_adv330B0Span2p82_0_0,cap_adv330B0Span2p82_0_1,cap_adv330B0Span2p82_0_2,cap_adv330B0Span2p82_0_3,cap_adv330B0Span2p82_0_4,cap_adv330B0Span2p82_0_5,cap_adv330B0Span2p82_0_6,cap_adv330B0Span2p82_0_7,cap_adv330B0Span2p82_0_8,cap_adv330B0Span2p82_0_9,cap_adv330B0Span2p82_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span2p82_0_0 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 217331298396580669034013757918160163015751282594020166753947656779280876991714908771928979690208399483284174344630200611075293763927159173592135427077649690955054082851812983628390681036427493558219287504407370992139851292591968233435372511830272 (-2088362394518044576047/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_1 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 2645945591259225973254337039994686229215713947705652723603127232531266805493153118626283935019283959855969596351199871139471997644484391206255000735179047129217619364046512721341956444435064061746368123227431180610813482577909220478679744742850818 (-208931312686652276007/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_2 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 455341020473539888534946363902840539427232817278313374322316038618424976609831349654416691071431764770177151255966188042927948701475008622548730021949776989567095575967078611487861565515384007562757831764109991742392952168952630212015453082239232 (-16540413522739541283/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_3 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1264560442571316867011646927649945856575268098067115332347594049731307392650602729936653045932463205890133960044416069136047467082316181479765973225987304784556690460029446953016945676529050987364035056382273681279738583639478272252813518875472002 (-2034099728734834802337/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_4 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 908317864455003837287704640980460549850883061270604150812145948597235310333517490156943649117019208245766755252177719770720615237455882824451097086983489181116250458677531963688617882927084548441525112897683376268409681523122897248688023270174980 (-2092489193099271922707/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_5 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 740968518290782096551740806407612020096292775707057882051376717548591620839417419356392499428007067041726897883077412218398181566180304411521343434364136500890217897365161934133199970683488062337165303222804107413456494382090911778728305334042880 (-2069925244224565160787/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_6 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 654953007485691466053077336979003008788177362999055559942061078241492323370711451641263025086629698503337958459939680722158763392610300237679513981814821783855244062611670218085567751649394442838445296794834813790612078844099530238140182000988416 (-2080552952191727833599/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_7 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 965102701412339874386758591437329031302219209273417054756104019834925014981235724484007883239869277077899488643103800778831037551468923099007610445989494295861756691436080358570410184936052072254684076912995438312463806252167644323193723790196992 (-2079626753299404906507/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_8 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1672933791946266930679667365842380401271751949782952024864882615588867196800170457932015848675743185941440965741684381330244943871680813423574777649403143733494417578766795049997092264423562163430758609295890736683432883107978541353617290453008512 (-2040601747652271509949/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_9 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1428506652963219689189856520998499089253248735874109551569419172590533000399667104661174190232436504886166897662635780304621739152087419158975917493468758035702483146988302417538053297356619769658857350593873655199221520763454315246501319761424514 (-2086327400460740092617/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_10 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 2717756069426978712107119353707974705657287530720196380445736847516965761643687589596546227827746621740042937418993620382354904376732203446616718389008156103099110130112394335984696245605075226638185177564338899966485972564262339044989940584431746 (-413892779542967919/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_11 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1154661562695807507792509807956284006081836578144939579389106431849082012878274208034123673220848249191993644262183749906930614716483507018427588356738934750123092001785100152616181910450175006978148655656555084617692172243106561517101641626013952 (-2090254576987002261723/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_12 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1462457187058335362708285572482669070751916581065018367160968653667376240716932805636513319633546248854956172492419994105968862848799855638000275207080329266563919380185830046187579775673534987809952867214990846977966702540525500076290093759254784 (-104544294075485260749/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_13 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 949998164046778406100028395331261597589086789989891878228878442237401576144630719320765163459218075361059258678392986158665332903545066371673760731846197675406741106305490195928249751241639699249767228828666486306894467889337510140479034012668034 (-419084909234069576313/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_14 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1430945088538075026067859323625119908487273355418733398069444480819363311056120179356759100417667294364146873241228717148333260879514316177474693083862526048287401204402330945137513514825648873942170894668777520741509192718933422746946503276007554 (-519243456350236481577/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_15 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1074543493905696767729397946766185076054639063204577107967618065935788887690526126815074538860313862133531313146977053208113337128461833414635492218257724458804100611401191507808394841386226103200633208899956003421241266445431425936299157247664258 (-417345884401337518329/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_16 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3073071142363836197000692602890277164105700767712393004606810167678297726359113763529593010679588903067864250311121905657853112000127253973385684959217246634901008761537620008774736286024929740524809898384630044520414240456177425502756993754267776 (-199560427536267749949/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_17 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1545700132252848421420099772768948221017386894836342724332640807716165091777973990954651692416359608483896792524267922808929428596916777366378576977480167364632888424989224475850720725888953952009105013502599728121361822617919061969540106587754626 (-515127339000144600957/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_18 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 2329008614000915581181291016169318415147822728424583936052460734271000004783356753873845733017161716011050334348116455487907605796458226742906730881731795739755786516030685122956825742708942525448441469728912289673409882055170967017161109096530182 (-2065846532032239483/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_19 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1153516956343313363782947274597944611678870523185528923948111278947962214272892178086473435361960796215999723939815663403681314917564164858898065647767655660444204817544412948366819400356850429043024528123646881225782293356328984455524829705965698 (-1019340081677806407393/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_20 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 1619441886194586713486680072880337142467256429781314009340606733430263104573008941500968361713395485281932117507869366007427315918436708737400668352339328417757538922141793356949435265964408117217642467606695723433704487515787780225461502087581958 (-204552126964583389863/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_21 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3523008830392064462056470965630796004669258391597764017387911849048995064005957545264431829631058690814186032272836890176565351288813150843476444288391026906409981753434227082474040590806192196702449345280197055906238967523936595732630447540052098 (-405768589802537889/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_22 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3342845357726113053982729839580597348933690689210115574262331510528128890805511080191536820573998897076728917009592912964129381996526536602677893545948295696704316681277107797629863971745129122908837170536258560361723335624039098151492545958285442 (-16716196732287799917/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_0_23 : ReplayLeaf 110 11 := (decodeReplayLeaf 16 3275909719047423222991441484357657185094674949987818966981216306982301230408079405677801022915771193073166434973156620310349038549686427345173102564554624838672234344691497838902099472123407296546894097368933694871091355463645155797401542778630274 (-1962321416020653702783/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p82_0 : ChartTree 110 11 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p82_0_0)
          (.leaf leaf_adv330B0Span2p82_0_1))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B0Span2p82_0_2)
            (.leaf leaf_adv330B0Span2p82_0_3))
          (.leaf leaf_adv330B0Span2p82_0_4)))
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p82_0_5)
              (.leaf leaf_adv330B0Span2p82_0_6))
            (.leaf leaf_adv330B0Span2p82_0_7))
          (.leaf leaf_adv330B0Span2p82_0_8))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B0Span2p82_0_9)
              (.leaf leaf_adv330B0Span2p82_0_10))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_adv330B0Span2p82_0_11)
                (.leaf leaf_adv330B0Span2p82_0_12))
              (.leaf leaf_adv330B0Span2p82_0_13)))
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p82_0_14)
              (.leaf leaf_adv330B0Span2p82_0_15))
            (.leaf leaf_adv330B0Span2p82_0_16)))))
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p82_0_17)
          (.leaf leaf_adv330B0Span2p82_0_18))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv330B0Span2p82_0_19)
            (.leaf leaf_adv330B0Span2p82_0_20))
          (.split 1 true
            (.leaf leaf_adv330B0Span2p82_0_21)
            (.leaf leaf_adv330B0Span2p82_0_22))))
      (.leaf leaf_adv330B0Span2p82_0_23))

private theorem support_adv330B0Span2p82_0 : ∀ j, ((model_adv330B0Span2p82_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p82_0_0_valid : leaf_adv330B0Span2p82_0_0.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p82_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_1_valid : leaf_adv330B0Span2p82_0_1.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p82_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_2_valid : leaf_adv330B0Span2p82_0_2.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv330B0Span2p82_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_3_valid : leaf_adv330B0Span2p82_0_3.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p82_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_4_valid : leaf_adv330B0Span2p82_0_4.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p82_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_5_valid : leaf_adv330B0Span2p82_0_5.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p82_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_6_valid : leaf_adv330B0Span2p82_0_6.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p82_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_7_valid : leaf_adv330B0Span2p82_0_7.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p82_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_8_valid : leaf_adv330B0Span2p82_0_8.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p82_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_9_valid : leaf_adv330B0Span2p82_0_9.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p82_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_10_valid : leaf_adv330B0Span2p82_0_10.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p82_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_11_valid : leaf_adv330B0Span2p82_0_11.Valid model_adv330B0Span2p82_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p82_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_12_valid : leaf_adv330B0Span2p82_0_12.Valid model_adv330B0Span2p82_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p82_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_13_valid : leaf_adv330B0Span2p82_0_13.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p82_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_14_valid : leaf_adv330B0Span2p82_0_14.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p82_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_15_valid : leaf_adv330B0Span2p82_0_15.Valid model_adv330B0Span2p82_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p82_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_16_valid : leaf_adv330B0Span2p82_0_16.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p82_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_17_valid : leaf_adv330B0Span2p82_0_17.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p82_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_18_valid : leaf_adv330B0Span2p82_0_18.Valid model_adv330B0Span2p82_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p82_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_19_valid : leaf_adv330B0Span2p82_0_19.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_adv330B0Span2p82_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_20_valid : leaf_adv330B0Span2p82_0_20.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_adv330B0Span2p82_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_21_valid : leaf_adv330B0Span2p82_0_21.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p82_0_21 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_22_valid : leaf_adv330B0Span2p82_0_22.Valid model_adv330B0Span2p82_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span2p82_0_22 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_0_23_valid : leaf_adv330B0Span2p82_0_23.Valid model_adv330B0Span2p82_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p82_0_23 (by decide +kernel)

private theorem valid_adv330B0Span2p82_0 : tree_adv330B0Span2p82_0.Valid model_adv330B0Span2p82_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p82_0_0_valid,leaf_adv330B0Span2p82_0_1_valid⟩,⟨⟨leaf_adv330B0Span2p82_0_2_valid,leaf_adv330B0Span2p82_0_3_valid⟩,leaf_adv330B0Span2p82_0_4_valid⟩⟩,⟨⟨⟨⟨leaf_adv330B0Span2p82_0_5_valid,leaf_adv330B0Span2p82_0_6_valid⟩,leaf_adv330B0Span2p82_0_7_valid⟩,leaf_adv330B0Span2p82_0_8_valid⟩,⟨⟨⟨leaf_adv330B0Span2p82_0_9_valid,leaf_adv330B0Span2p82_0_10_valid⟩,⟨⟨leaf_adv330B0Span2p82_0_11_valid,leaf_adv330B0Span2p82_0_12_valid⟩,leaf_adv330B0Span2p82_0_13_valid⟩⟩,⟨⟨leaf_adv330B0Span2p82_0_14_valid,leaf_adv330B0Span2p82_0_15_valid⟩,leaf_adv330B0Span2p82_0_16_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p82_0_17_valid,leaf_adv330B0Span2p82_0_18_valid⟩,⟨⟨leaf_adv330B0Span2p82_0_19_valid,leaf_adv330B0Span2p82_0_20_valid⟩,⟨leaf_adv330B0Span2p82_0_21_valid,leaf_adv330B0Span2p82_0_22_valid⟩⟩⟩,leaf_adv330B0Span2p82_0_23_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p82_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p82_0.orders model_adv330B0Span2p82_0.signs := by
    simpa only [model_adv330B0Span2p82_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p82_0.orders model_adv330B0Span2p82_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p82_0.orders model_adv330B0Span2p82_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p82_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p82_0_0_valid
    · exact cap_adv330B0Span2p82_0_1_valid
    · exact cap_adv330B0Span2p82_0_2_valid
    · exact cap_adv330B0Span2p82_0_3_valid
    · exact cap_adv330B0Span2p82_0_4_valid
    · exact cap_adv330B0Span2p82_0_5_valid
    · exact cap_adv330B0Span2p82_0_6_valid
    · exact cap_adv330B0Span2p82_0_7_valid
    · exact cap_adv330B0Span2p82_0_8_valid
    · exact cap_adv330B0Span2p82_0_9_valid
    · exact cap_adv330B0Span2p82_0_10_valid
  have hExtra : model_adv330B0Span2p82_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p82_0.extra.bound := by
    simp only [model_adv330B0Span2p82_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p82_0.signs i (model_adv330B0Span2p82_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p82_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p82_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p82_0 valid_adv330B0Span2p82_0
private def model_adv330B0Span2p82_1 : ChartReplay 64 22 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 248240492702054879522576669617051607465865280335794475491769978046692938785756670876765850023769685286249389817547654717858469858628541754971913633709789865995960008846905887718053972895685348867757437012608535580479763065013498572494072137891527219224193775552854775146433690203768049592657238098476696471586000077452109113378255762893560144731196342933119975559340637225335679581486019160017768801536744783066669120631821812416397799866218951773005047584014895526240265449984347427205232600080686605450356196188779904656280293797877883310553685656642245597292208943192 j.val
  caps := ![cap_adv330B0Span2p82_0_0,cap_adv330B0Span2p82_0_1,cap_adv330B0Span2p82_0_2,cap_adv330B0Span2p82_0_3,cap_adv330B0Span2p82_0_10,cap_adv330B0Span2p82_0_5,cap_adv330B0Span2p82_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p82_1_0 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3044925114832543010419690860260593676604472901714177880303540777427941474365903314429634537228417384247017476248409205632046933759439412962795452932350621139481017762662711707409262865550852049284415845410996289044707059569738823031120043952922880 (-519073831541651178927/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_1 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3483555777855528661687077408519377235697041024649907651003717527008987964157546563541551149132701467247150432510230465925930461831007162246474564404099467174700684197493110418361581752957464380143058817668453203230045403661859638737803677991161985 (-200612259776704797843/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_2 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3556172122033199086890407904390359637822219978284536539509669434257206073238858933096442203063658254782532188170488345700659198941422360025789028564776211071534891603819658955886253802052757359621262080793097400412745909004107985074980970559643778 (-2047941165431791062783/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_3 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 1394160075276495028783497498018612568178292956388646144573337268556168109883238097040717443726255235850880905505652026756365262359555735696195332027026658412712152186693275542056073146214104772464357082833927531266502497838994481340805351026425986 (-4128817341301101/1000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_4 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 2891721153832803715496557139162884820332393070329666648926213754488041588417968885220066253462855499073940454970466804893728810406800949938563132796723947879193754563514006189858649402050270808726695394918817898647082874226872907991607631135936642 (-32150285099911578951/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_5 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 1920566657008714489654836113244522540926479549751438785755981404050810154987210552360536829138394401091825824371001322497865911369447355664694890154504232022623051961710139236701653398806058221426018512711238735287215286704577211747236852562419973 (-523668136086797722797/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_1_6 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 2392850580498994085251059751682281719824173721251073785995081328266775728911943394681771052255409861517245200398103601538097394828747962938371685978529628970151171467734288444070580713246104313558092833581588081216458617084169777378835388493529218 (-1032444829364795661051/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p82_1 : ChartTree 22 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p82_1_0)
          (.leaf leaf_adv330B0Span2p82_1_1))
        (.leaf leaf_adv330B0Span2p82_1_2))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p82_1_3)
        (.leaf leaf_adv330B0Span2p82_1_4)))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p82_1_5)
      (.leaf leaf_adv330B0Span2p82_1_6))

private theorem support_adv330B0Span2p82_1 : ∀ j, ((model_adv330B0Span2p82_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p82_1_0_valid : leaf_adv330B0Span2p82_1_0.Valid model_adv330B0Span2p82_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p82_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_1_valid : leaf_adv330B0Span2p82_1_1.Valid model_adv330B0Span2p82_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p82_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_2_valid : leaf_adv330B0Span2p82_1_2.Valid model_adv330B0Span2p82_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p82_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_3_valid : leaf_adv330B0Span2p82_1_3.Valid model_adv330B0Span2p82_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p82_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_4_valid : leaf_adv330B0Span2p82_1_4.Valid model_adv330B0Span2p82_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p82_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_5_valid : leaf_adv330B0Span2p82_1_5.Valid model_adv330B0Span2p82_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p82_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_1_6_valid : leaf_adv330B0Span2p82_1_6.Valid model_adv330B0Span2p82_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p82_1_6 (by decide +kernel)

private theorem valid_adv330B0Span2p82_1 : tree_adv330B0Span2p82_1.Valid model_adv330B0Span2p82_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p82_1_0_valid,leaf_adv330B0Span2p82_1_1_valid⟩,leaf_adv330B0Span2p82_1_2_valid⟩,⟨leaf_adv330B0Span2p82_1_3_valid,leaf_adv330B0Span2p82_1_4_valid⟩⟩,⟨leaf_adv330B0Span2p82_1_5_valid,leaf_adv330B0Span2p82_1_6_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p82_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p82_1.orders model_adv330B0Span2p82_1.signs := by
    simpa only [model_adv330B0Span2p82_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p82_1.orders model_adv330B0Span2p82_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p82_1.orders model_adv330B0Span2p82_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p82_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p82_0_0_valid
    · exact cap_adv330B0Span2p82_0_1_valid
    · exact cap_adv330B0Span2p82_0_2_valid
    · exact cap_adv330B0Span2p82_0_3_valid
    · exact cap_adv330B0Span2p82_0_10_valid
    · exact cap_adv330B0Span2p82_0_5_valid
    · exact cap_adv330B0Span2p82_0_4_valid
  have hExtra : model_adv330B0Span2p82_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p82_1.extra.bound := by
    simp only [model_adv330B0Span2p82_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p82_1.signs i (model_adv330B0Span2p82_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p82_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p82_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p82_1 valid_adv330B0Span2p82_1
private def model_adv330B0Span2p82_2 : ChartReplay 64 20 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 18448721172008357431513214831255891235077819221998555227410518773479514286772172079409031665871802491703321522012844018229751977502109662528183564470661196281436219614437745703462730734967883323614592476307571630144227036000252258944237266209975350581851692290479263300177079981585581217202009486060768419712921621827331807075076765574197839133382793456737308755252752043203854203163021168057391988008932012026927408032042113789380009478747385617812402211514628083088032676239233599098570991059262538569458752026978952 j.val
  caps := ![cap_adv330B0Span2p82_0_0,cap_adv330B0Span2p82_0_2,cap_adv330B0Span2p82_0_4,cap_adv330B0Span2p82_0_3,cap_adv330B0Span2p82_0_10,cap_adv330B0Span2p82_0_5,cap_adv330B0Span2p82_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p82_2_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3044906621511264320233143441224630182615408074960229873834064291998196708214411432378725459498380017417687721212015856967428590974387748563764416363516987066294574164464761964738390411142759804742033575442608484046355837367764219027461978654798080 (-2076294278653444328751/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3490081055104454549634625627037545285540345659257240799779625005108036235766500517307357131304689059657890627245346071349816607193561069182086825792436135370463546618511743238585498732681319716610859742351143811976702808497091787579525241853902977 (-1004940194941587027/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3556148810029615385601131683197991597414950740251013977083712895474359627794038257980776167552276314063351937455630287414893552555542022805886674664978170375100503270537883591287264592149681851751890666891568334132160778272415009278528229936234626 (-2047927742660677101/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3179702017947019768302181259912742254679192687263004071358222304332052038722267318536360176547113887851543061987925195539908773274223912452822787784109328630560741380207592964844827457313315004951794023524193156901633981087486979348031212415369346 (-515630858254881688941/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2892482922387897521261591949661376092556931220608743731609688113819204869883090968718133443890859306219966628729424085379199780434936715046698534475973601449357448239857055955534073842491279492389396857066681243130654090453981566628792544965234818 (-2058315803804126487/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_5 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2738454628103892838984956933371781305174341337636117836472459672094258812949705670845899674725358656327619424413926618421139742383555660353788664745388911545821169678681548673080840957301962725661327287343330224718126565246642799113731248871469186 (-520487016280258207647/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p82_2_6 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2515471042129046173651774484070448884183817310503980537069299429716707601681883236394060828089401394404894393497984608945686195012054344853408024600362415585891588842835289136484586158354855634778308460836590156420033728573687119170572878962737282 (-2064165206852091655533/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p82_2 : ChartTree 20 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p82_2_0)
          (.leaf leaf_adv330B0Span2p82_2_1))
        (.leaf leaf_adv330B0Span2p82_2_2))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p82_2_3)
        (.leaf leaf_adv330B0Span2p82_2_4)))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p82_2_5)
      (.leaf leaf_adv330B0Span2p82_2_6))

private theorem support_adv330B0Span2p82_2 : ∀ j, ((model_adv330B0Span2p82_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p82_2_0_valid : leaf_adv330B0Span2p82_2_0.Valid model_adv330B0Span2p82_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p82_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_1_valid : leaf_adv330B0Span2p82_2_1.Valid model_adv330B0Span2p82_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p82_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_2_valid : leaf_adv330B0Span2p82_2_2.Valid model_adv330B0Span2p82_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p82_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_3_valid : leaf_adv330B0Span2p82_2_3.Valid model_adv330B0Span2p82_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p82_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_4_valid : leaf_adv330B0Span2p82_2_4.Valid model_adv330B0Span2p82_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p82_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_5_valid : leaf_adv330B0Span2p82_2_5.Valid model_adv330B0Span2p82_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p82_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p82_2_6_valid : leaf_adv330B0Span2p82_2_6.Valid model_adv330B0Span2p82_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p82_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv330B0Span2p82_2_6 (by decide +kernel)

private theorem valid_adv330B0Span2p82_2 : tree_adv330B0Span2p82_2.Valid model_adv330B0Span2p82_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p82_2_0_valid,leaf_adv330B0Span2p82_2_1_valid⟩,leaf_adv330B0Span2p82_2_2_valid⟩,⟨leaf_adv330B0Span2p82_2_3_valid,leaf_adv330B0Span2p82_2_4_valid⟩⟩,⟨leaf_adv330B0Span2p82_2_5_valid,leaf_adv330B0Span2p82_2_6_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p82_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p82_2.orders model_adv330B0Span2p82_2.signs := by
    simpa only [model_adv330B0Span2p82_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p82_2.orders model_adv330B0Span2p82_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p82_2.orders model_adv330B0Span2p82_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p82_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p82_0_0_valid
    · exact cap_adv330B0Span2p82_0_2_valid
    · exact cap_adv330B0Span2p82_0_4_valid
    · exact cap_adv330B0Span2p82_0_3_valid
    · exact cap_adv330B0Span2p82_0_10_valid
    · exact cap_adv330B0Span2p82_0_5_valid
    · exact cap_adv330B0Span2p82_0_9_valid
  have hExtra : model_adv330B0Span2p82_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p82_2.extra.bound := by
    simp only [model_adv330B0Span2p82_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p82_2.signs i (model_adv330B0Span2p82_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p82_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p82_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p82_2 valid_adv330B0Span2p82_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p82_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p82_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p82_2 p ha hb X h

#print axioms solution
