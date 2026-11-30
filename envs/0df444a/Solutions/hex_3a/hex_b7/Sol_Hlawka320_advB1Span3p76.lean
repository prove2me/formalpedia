-- Prove2me | solution 1 for Hlawka320.advB1Span3p76
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:49:43.070134+00:00
-- url     : https://prove2.me/submissions/891c51d5-1556-439e-aeaf-6bdfc4b16141

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span3p76_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_0_valid : cap_adv320B1Span3p76_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_1_valid : cap_adv320B1Span3p76_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_2_valid : cap_adv320B1Span3p76_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_3_valid : cap_adv320B1Span3p76_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_4_valid : cap_adv320B1Span3p76_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_5_valid : cap_adv320B1Span3p76_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_6_valid : cap_adv320B1Span3p76_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_7_valid : cap_adv320B1Span3p76_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_8_valid : cap_adv320B1Span3p76_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_9_valid : cap_adv320B1Span3p76_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_0_10_valid : cap_adv320B1Span3p76_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p76_0 : ChartReplay 128 29 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3189520181562487444931290681740247786459989475245282432681951578553277065863272269778037006953071057361985460477169339068986983449979642909037374054857402612995552010723918839167710780243985071372009117148827269959621190920283657741905943560514719420023717293543275406342145605513558133257889223637850957540482317052398372266868901887936270973387193772940119146224722087258067672803038219082219141809327093758391192439902269135890208095440044988646224072736006186435283630895027330167913434431493974386396470385540054350028540516253750290657338979712644279758970815138465296677083500369454581599582805415852908655550619903008057855055640905276537945638186933428383996489943483302293551092846426168287686578670650984967687369890331364233184307477035139 j.val
  caps := ![cap_adv320B1Span3p76_0_0,cap_adv320B1Span3p76_0_1,cap_adv320B1Span3p76_0_2,cap_adv320B1Span3p76_0_3,cap_adv320B1Span3p76_0_4,cap_adv320B1Span3p76_0_5,cap_adv320B1Span3p76_0_6,cap_adv320B1Span3p76_0_7,cap_adv320B1Span3p76_0_8,cap_adv320B1Span3p76_0_9,cap_adv320B1Span3p76_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span3p76_0_0 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3547431266754291559756150195167236569691819668577845330664518819610011416107930272597681279986156425115790196548580658208106650821129143182680349384688399722928067485642239408775275077565957883651555418829155735457153262696161568579165236574257408 (-1021453733933694387/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_1 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3512330995061199700835381164133074526931402141232328911978890008378094250928372863903255340664139540179354628923049199552590303901506538212552701346114556573104709600118875578623433096771475475163410463938623836019407240689785561284929013384708352 (-31604590616458059/7812500000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_2 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3376880752723659412252109174548961132734858840000930121642060390092488341428301780554889394084925097092266377223332531283624143397907495390916825257503189242123102917998082915814341339125116388337035528808422039806254790955837373209219444003537152 (-972345101294333037/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_3 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3148215132856332337979441871828521383269098160336127469801997228667172241947038162547005316642537918172879993399928353904499010382037195347761767057799301490514420126099498341174658929135762413545213693879696816725835315943319574638706334262349952 (-362601087012843177/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_4 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3246409641788421645578905132598862577957747171772930491670519215588769807133234539865755425789365910936399301536748282329171960087961249987307737978551321738401305161662253481523088261244703129403024613242442598713886468217240789494923735586799872 (-373910816392681293/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_5 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3138029610575451860321461411638802677675854432537402617612523837428215373817779984833036535752423477096672533992354371983148617082864445742226930321336829577435733662757650437360702573914785060129234884760326962309308375365984534864843774414020738 (-1807139775929712297/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_6 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3438705202057959046444947719571524834018915243476194033296590124900859581637759430189967019583543844176365549768955782297031254860368061034842404246619003310996211947900082576363063473827308870348384646605225545065814444924632894945770083630133378 (-1980293888878754097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_7 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3297093532055918302949514592266727397220785296082788927453613421196455530316222954952806531069270336032428858979397735636409220481939783177097580463781244954111447408891907673217892638632673232331792581334113879728294922448843977815143656390738048 (-59335690332326363367/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_0_8 : ReplayLeaf 29 11 := (decodeReplayLeaf 16 3390472119657722364017457369123482335013277120826222740274462424038237040233424924400038298616247901053377121061188810013776540173314530740386368975283102245733121041928285357822838298257547990477515125394131381612329835104009656641978754960040070 (-1952517270295652259/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p76_0 : ChartTree 29 11 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv320B1Span3p76_0_0)
                  (.leaf leaf_adv320B1Span3p76_0_1))
                (.leaf leaf_adv320B1Span3p76_0_2))
              (.leaf leaf_adv320B1Span3p76_0_3))
            (.leaf leaf_adv320B1Span3p76_0_4))
          (.leaf leaf_adv320B1Span3p76_0_5))
        (.leaf leaf_adv320B1Span3p76_0_6))
      (.leaf leaf_adv320B1Span3p76_0_7))
    (.leaf leaf_adv320B1Span3p76_0_8)

private theorem support_adv320B1Span3p76_0 : ∀ j, ((model_adv320B1Span3p76_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p76_0_0_valid : leaf_adv320B1Span3p76_0_0.Valid model_adv320B1Span3p76_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p76_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_1_valid : leaf_adv320B1Span3p76_0_1.Valid model_adv320B1Span3p76_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p76_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_2_valid : leaf_adv320B1Span3p76_0_2.Valid model_adv320B1Span3p76_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p76_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_3_valid : leaf_adv320B1Span3p76_0_3.Valid model_adv320B1Span3p76_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p76_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_4_valid : leaf_adv320B1Span3p76_0_4.Valid model_adv320B1Span3p76_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span3p76_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_5_valid : leaf_adv320B1Span3p76_0_5.Valid model_adv320B1Span3p76_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p76_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_6_valid : leaf_adv320B1Span3p76_0_6.Valid model_adv320B1Span3p76_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p76_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_7_valid : leaf_adv320B1Span3p76_0_7.Valid model_adv320B1Span3p76_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p76_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_0_8_valid : leaf_adv320B1Span3p76_0_8.Valid model_adv320B1Span3p76_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p76_0_8 (by decide +kernel)

private theorem valid_adv320B1Span3p76_0 : tree_adv320B1Span3p76_0.Valid model_adv320B1Span3p76_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p76_0_0_valid,leaf_adv320B1Span3p76_0_1_valid⟩,leaf_adv320B1Span3p76_0_2_valid⟩,leaf_adv320B1Span3p76_0_3_valid⟩,leaf_adv320B1Span3p76_0_4_valid⟩,leaf_adv320B1Span3p76_0_5_valid⟩,leaf_adv320B1Span3p76_0_6_valid⟩,leaf_adv320B1Span3p76_0_7_valid⟩,leaf_adv320B1Span3p76_0_8_valid⟩

theorem middlePrimal_replay_adv320B1Span3p76_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p76_0.orders model_adv320B1Span3p76_0.signs := by
    simpa only [model_adv320B1Span3p76_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p76_0.orders model_adv320B1Span3p76_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p76_0.orders model_adv320B1Span3p76_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p76_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p76_0_0_valid
    · exact cap_adv320B1Span3p76_0_1_valid
    · exact cap_adv320B1Span3p76_0_2_valid
    · exact cap_adv320B1Span3p76_0_3_valid
    · exact cap_adv320B1Span3p76_0_4_valid
    · exact cap_adv320B1Span3p76_0_5_valid
    · exact cap_adv320B1Span3p76_0_6_valid
    · exact cap_adv320B1Span3p76_0_7_valid
    · exact cap_adv320B1Span3p76_0_8_valid
    · exact cap_adv320B1Span3p76_0_9_valid
    · exact cap_adv320B1Span3p76_0_10_valid
  have hExtra : model_adv320B1Span3p76_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p76_0.extra.bound := by
    simp only [model_adv320B1Span3p76_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p76_0.signs i (model_adv320B1Span3p76_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p76_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p76_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p76_0 valid_adv320B1Span3p76_0
private def cap_adv320B1Span3p76_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_1_0_valid : cap_adv320B1Span3p76_1_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_1_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p76_1_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p76_1_2_valid : cap_adv320B1Span3p76_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p76_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p76_1 : ChartReplay 128 37 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3811559111511045987636716721059729537643694886832328939430475770470930562002266612608604291202878335227356386087022320843605192903259939500143755809460949934528050897031074113585798792581851272963289618379454266726250463933314599152854070906087608687107681091693314946875595838301798600697343686341840016606411862904711077680794458046734046417683908190159502208456928144220556523574654103996187709020032098379681392139408821687801191802305410403531722746194230545610254172836798218982963133611226811775054375892403741166022986722214139906430697097423139988445208433145894889575335475923782733845506847111321087983137099081129573677365717909539979377501971431299431237579932219924823437081136820016686575455081900944514759646315680503987944879406643667521512256736889531912798413773431360652286708394821502823495669708127340879271792541482896103024349536637651193928175185698585047327621291572724755814858847920274395136196576228378131100159352198450866650875 j.val
  caps := ![cap_adv320B1Span3p76_1_0,cap_adv320B1Span3p76_0_1,cap_adv320B1Span3p76_1_2,cap_adv320B1Span3p76_0_0,cap_adv320B1Span3p76_0_2,cap_adv320B1Span3p76_0_3,cap_adv320B1Span3p76_0_4,cap_adv320B1Span3p76_0_5,cap_adv320B1Span3p76_0_7,cap_adv320B1Span3p76_0_8,cap_adv320B1Span3p76_0_6,cap_adv320B1Span3p76_0_9,cap_adv320B1Span3p76_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span3p76_1_0 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3546665226502451617330218742938092088211905428613876617506691796842627212375859949411705428788461209387995857883388167427158026243995507724293361173148447235111402977568907421490458619620936173870072031820637297040233872859577916433735334800621824 (-2042466322081700679/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_1 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3397220827484012660021618722886558965296864026893041515478695499833629341899299690921668531650220307014480407040956007007588051347105369586821097896726007237119818802052558858842645277032907140792322247719452211221167739887988464628986837205864576 (-1956403708178988837/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_2 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3402646220961621493343849651353394553477585161094598538693308206821682453381916983583771274175182541443276364969473243019567103760360640776632008673999065539475666487283787133383288256536760597476313477713842308811233697085151330467482638840049792 (-39190562541858951/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_3 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3518392220180687674370893659629243708760375296388799144962079073695573999075510248573732579230563927996239355492827098414647103377259461330353995160342697825218274528189127765713280477181247763554266082798572992252405495169115224787064817367351555 (-8104737408286491/2000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_4 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3360294379385047718681633076617414133812732721758706309120275416463822344160113973419355685570948942559280228298147891873124295908156017430166085957385487722042326587478538285936658382779506281973849939670579217646859842580158578778295545071108355 (-1935138370880786679/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_5 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3124125940934161993675241738126192819550770828364667774511957447892538417802072834693122427692796276008746176397247213527845008554157762876311637224755449204430117891708892669452867094651737988112207587423188993649262127012059786773596072266891394 (-179913285867246776427/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_6 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3231544267346776866999468095856969846442132831618198430438164809589636988499041427298976842158250793002970451622920810293633629551339753120496521725776619396747092293387475727278484566773177175642253700598203979954033822606352974969164820438093952 (-93049664633659389/25000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_7 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3251820370843664388695046491469295553799497099227961395315530127347484279992715557162622421867028756751619474870548233986662134714974842380202429990024544637323492772533927193651961673234629626334261887952400214781311594072263566163312728379383936 (-468167501938433341731/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_8 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3449651919861442778566233369087518694774201928831075455750556050085735212944103199548077977776747859096271990664724744743552955796567685815135817999390563477668361774490471608854175311121060391690525443697804637253617841483126761152828668706836612 (-1986597925411504059/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_9 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3344957685720110484225716460508859563022716988478233612607862378863263612626401993255351739841903959404381645918567132752021937809411230011342878942929189620962379063092444399739396753511578709103073916195552706887827480968055626804232296361021570 (-1926306250432832097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p76_1_10 : ReplayLeaf 37 13 := (decodeReplayLeaf 16 3341109512078259883235456491420516496404521052235693954054520850747040609519216354048187309280006662737556618001092103331106929622909381588506841937316794052293369126295358551484886252084092592154742296082092808034643858754096079621005510042415238 (-384818027924975089683/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p76_1 : ChartTree 37 13 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 true
                (.split 1 false
                  (.split 2 false
                    (.split 0 false
                      (.leaf leaf_adv320B1Span3p76_1_0)
                      (.leaf leaf_adv320B1Span3p76_1_1))
                    (.leaf leaf_adv320B1Span3p76_1_2))
                  (.leaf leaf_adv320B1Span3p76_1_3))
                (.leaf leaf_adv320B1Span3p76_1_4))
              (.leaf leaf_adv320B1Span3p76_1_5))
            (.leaf leaf_adv320B1Span3p76_1_6))
          (.leaf leaf_adv320B1Span3p76_1_7))
        (.leaf leaf_adv320B1Span3p76_1_8))
      (.leaf leaf_adv320B1Span3p76_1_9))
    (.leaf leaf_adv320B1Span3p76_1_10)

private theorem support_adv320B1Span3p76_1 : ∀ j, ((model_adv320B1Span3p76_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p76_1_0_valid : leaf_adv320B1Span3p76_1_0.Valid model_adv320B1Span3p76_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_adv320B1Span3p76_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_1_valid : leaf_adv320B1Span3p76_1_1.Valid model_adv320B1Span3p76_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p76_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_2_valid : leaf_adv320B1Span3p76_1_2.Valid model_adv320B1Span3p76_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p76_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_3_valid : leaf_adv320B1Span3p76_1_3.Valid model_adv320B1Span3p76_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p76_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_4_valid : leaf_adv320B1Span3p76_1_4.Valid model_adv320B1Span3p76_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p76_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_5_valid : leaf_adv320B1Span3p76_1_5.Valid model_adv320B1Span3p76_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p76_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_6_valid : leaf_adv320B1Span3p76_1_6.Valid model_adv320B1Span3p76_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p76_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_7_valid : leaf_adv320B1Span3p76_1_7.Valid model_adv320B1Span3p76_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p76_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_8_valid : leaf_adv320B1Span3p76_1_8.Valid model_adv320B1Span3p76_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p76_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_9_valid : leaf_adv320B1Span3p76_1_9.Valid model_adv320B1Span3p76_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p76_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p76_1_10_valid : leaf_adv320B1Span3p76_1_10.Valid model_adv320B1Span3p76_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p76_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p76_1_10 (by decide +kernel)

private theorem valid_adv320B1Span3p76_1 : tree_adv320B1Span3p76_1.Valid model_adv320B1Span3p76_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p76_1_0_valid,leaf_adv320B1Span3p76_1_1_valid⟩,leaf_adv320B1Span3p76_1_2_valid⟩,leaf_adv320B1Span3p76_1_3_valid⟩,leaf_adv320B1Span3p76_1_4_valid⟩,leaf_adv320B1Span3p76_1_5_valid⟩,leaf_adv320B1Span3p76_1_6_valid⟩,leaf_adv320B1Span3p76_1_7_valid⟩,leaf_adv320B1Span3p76_1_8_valid⟩,leaf_adv320B1Span3p76_1_9_valid⟩,leaf_adv320B1Span3p76_1_10_valid⟩

theorem middlePrimal_replay_adv320B1Span3p76_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p76_1.orders model_adv320B1Span3p76_1.signs := by
    simpa only [model_adv320B1Span3p76_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p76_1.orders model_adv320B1Span3p76_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p76_1.orders model_adv320B1Span3p76_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p76_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p76_1_0_valid
    · exact cap_adv320B1Span3p76_0_1_valid
    · exact cap_adv320B1Span3p76_1_2_valid
    · exact cap_adv320B1Span3p76_0_0_valid
    · exact cap_adv320B1Span3p76_0_2_valid
    · exact cap_adv320B1Span3p76_0_3_valid
    · exact cap_adv320B1Span3p76_0_4_valid
    · exact cap_adv320B1Span3p76_0_5_valid
    · exact cap_adv320B1Span3p76_0_7_valid
    · exact cap_adv320B1Span3p76_0_8_valid
    · exact cap_adv320B1Span3p76_0_6_valid
    · exact cap_adv320B1Span3p76_0_9_valid
    · exact cap_adv320B1Span3p76_0_10_valid
  have hExtra : model_adv320B1Span3p76_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p76_1.extra.bound := by
    simp only [model_adv320B1Span3p76_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p76_1.signs i (model_adv320B1Span3p76_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p76_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p76_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p76_1 valid_adv320B1Span3p76_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p76_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p76_1 p ha hb X h

#print axioms solution
