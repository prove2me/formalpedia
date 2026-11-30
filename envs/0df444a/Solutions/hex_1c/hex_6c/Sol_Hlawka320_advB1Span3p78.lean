-- Prove2me | solution 1 for Hlawka320.advB1Span3p78
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:52:41.146136+00:00
-- url     : https://prove2.me/submissions/a645ceda-d4f5-440e-9e02-c49b6b861c0d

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
private def cap_adv320B1Span3p78_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_0_valid : cap_adv320B1Span3p78_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_1_valid : cap_adv320B1Span3p78_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_2_valid : cap_adv320B1Span3p78_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_3_valid : cap_adv320B1Span3p78_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_4_valid : cap_adv320B1Span3p78_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_5_valid : cap_adv320B1Span3p78_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_6_valid : cap_adv320B1Span3p78_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_7_valid : cap_adv320B1Span3p78_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_8 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_8_valid : cap_adv320B1Span3p78_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_9_valid : cap_adv320B1Span3p78_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_10_valid : cap_adv320B1Span3p78_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_11_valid : cap_adv320B1Span3p78_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_12_valid : cap_adv320B1Span3p78_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_13_valid : cap_adv320B1Span3p78_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_14_valid : cap_adv320B1Span3p78_0_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_14) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_15_valid : cap_adv320B1Span3p78_0_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_15) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_16 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_16_valid : cap_adv320B1Span3p78_0_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_16) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_0_17 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_0_17_valid : cap_adv320B1Span3p78_0_17.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_0_17) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p78_0 : ChartReplay 128 65 18 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 336540758525576186434955316038895684100253460406699157997137914963925067508807875241353261115843566292515025490908218667520293792389395086221363348520885864165782447317245323535668946798204501713844524373034986225773035317707498445610842820144888221389066355795164384002097068211832069220758738382093585888878910159450112182742842228081756509062432354400888878553017092777200567556974319172630980545681366123802586245322834552686623050306128592895592374563452511260689650987821815435443641763344713344416017552643130394468365234155166795378679296378851211999405669309708039174926777012608966705294245638153507735532190589511693491744556779715183031022952215501029259945388595689664234791634018579375773264900727998216164282675295343338460147963321180351162080360093508500036041763936034753596550757755988651038233979450641747601432457314942750277620101654051966766389219539962260421375500634476500501119895716872850583266110301547488304766216737332303084839509301125951520173520238117666691717144300950521823699286137299272960855937864076410136788143709594221638459842103942980456271985450093833491085802734995655837763399062399892601646952844545378988510643407471100582296728721357128199820790018774392101299161644507398868084677352046631275997994489163878557582664578376580762478950657051926746784805865107673362284148637033879200353653460766144231724100942663976350434502646046540732387133472397413159564674047211954759460745099203094566675338308004423090429501208485284310531826478326590087479467121767435360057672686954053605024146180270035263579500828738250056437604667185485278409428753883355751576107632734810942395634921922137271964324718854094673618704048649048144339630025 j.val
  caps := ![cap_adv320B1Span3p78_0_0,cap_adv320B1Span3p78_0_1,cap_adv320B1Span3p78_0_2,cap_adv320B1Span3p78_0_3,cap_adv320B1Span3p78_0_4,cap_adv320B1Span3p78_0_5,cap_adv320B1Span3p78_0_6,cap_adv320B1Span3p78_0_7,cap_adv320B1Span3p78_0_8,cap_adv320B1Span3p78_0_9,cap_adv320B1Span3p78_0_10,cap_adv320B1Span3p78_0_11,cap_adv320B1Span3p78_0_12,cap_adv320B1Span3p78_0_13,cap_adv320B1Span3p78_0_14,cap_adv320B1Span3p78_0_15,cap_adv320B1Span3p78_0_16,cap_adv320B1Span3p78_0_17]
  extra := asRow 0 0

private def leaf_adv320B1Span3p78_0_0 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3547017875906383765490838288134114660751773549085780437908704997815892554336545413041928073719871284391826266336414565145087323393803937598469983305670569278163721814448407375931368422639513790370936006006902851416105095169736440608087951631114496 (-1021334710331242007679/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_1 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3541214254938229339557693346511224514713120745768233375419608264484171378235669772819052355790665548474542105450002661668870116277063780314033188758050811756557803332269371583535257633633452827408063378059088330523300890606975142694547118807449728 (-2039327193813352629/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_2 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3542121469558139673198283827952637674274100644239874320991927594991196734309770413487632908936057701486882477653959785529949307646237530317313335874288055641891408434479821146214411505027385057830088396705059521320047498339203990130127934541512834 (-2039849604062457663/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_3 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3501878465686759315515192934395948457312582547691330387796621902283035525771329611073024979075207513879643520400761524364428910441655065591663933112162187508920732733233167053285803150020855622489027474321172654571760344451523635139744856230035712 (-50416858738800040677/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_4 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3498717566376259441532251728734975338823568869047005970236776472346386162785432852245921247821767693856424018778105302689733288307469152309920605036427388726462720430827519930272352882512466654892321324608576086897669249648362808873522257779335298 (-1007427034510313901/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_5 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3394631189472505298175594070788757792461257525253079894503856460821446384239678957413187361439909440548694298747757657037698038679823236775379126343992266157424852010844106264460635629948631443205374965943951973204007497789274688259381883507298434 (-977456196227315211/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_6 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3420673484497157297269501244426576214118415658907147328447943946125994261499943512799958663012244375270564391339655267363458150193825592006092465222729695860287417666862999379653151768664128042979527069988426650993397675205370418277347810138656896 (-1969909750892595129/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_7 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3510802873691090025824469664542333812264343830629348711676047101691316034970278723787020621237841151332093987457217213820234780320296359300065470614337187681004008132564363744003263298975058792979256871224314174020095141724468224399913225971503234 (-202181373551787837/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_8 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3520335373355382139155214492377882173017221212018939136552749786218620281257876985745235113936741436841520094792283396571412701535793093484570151868068632203327309083993420176936058515782966120536527290595652285222439395830390504209641979191517312 (-126706462073238459/31250000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_9 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3390120199567868519744486005756734167370766373571819650183480321344849002318144767887189659193032509231270461939896235682180388343977712451793207768158712082063407161061830149793853772242376445967109359707761661843094890775014810774666265457197186 (-488078660086528827/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_10 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3413564495516040860999034585950666540520571952185986940988232326923263382811823727978510699121586847159220154346744560319511356084367288015917232195032605062871074756977529009642867144235273655525086447874946143259862233900764713512253299703697536 (-1965815805070585797/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_11 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3193900122100610392248557161400513674415979940247987150911411625168366399148367266622380773636717122295563065794834212615988080278590007536769274750663910641786879931171588205390102032205822830975666726461812854581978551420365375931272083702440066 (-459828677097726267/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_12 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3433217973165257393058099827733292559511186827133560148468488340339182146401212464535630717780522455340435659724628159596085902188969032823003883977728839107642034940240535438671680411736313652079802276550121452770619010235236591012024840498675980 (-395426775939386493/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_13 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3314927605501419638273339891996766338696009671671869506341914196772912419772898174748330029122448011950282636091391736800079629026466913435758682427298581086619845698839389947890179190509580535289710365201382186867413825922394282446429491643093120 (-381802478579976303/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_14 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3486860117617128133298538898793118016094230488769745941479746466048396884851039233296426981340920467680604855805561349838546882769171131474483429209981038588143599633243714679772157721982837915692548196476699724514739346418364994405474303597539458 (-2008025516031781467/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_15 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3321943893453760568764873619530182486890922089702239558463766342248981829165095796895633868357266589697154965379708611033453364920927954987241541373288509731863734336490572405076616339707750140746530278970855130054614898979809274936361278080848006 (-382610595425814117/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_0_16 : ReplayLeaf 65 18 := (decodeReplayLeaf 16 3383385036145894945683777856086978581854563622831287244587158008232053970332139432569206136676223429123594735933404723905344878913834966213476526421367154240437611588107044805592107155897811262315693378695762500120060517183099387467901854992806016 (-3805538909923611/976562500000000:ℚ) true)

private def tree_adv320B1Span3p78_0 : ChartTree 65 18 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.split 0 false
                        (.split 0 true
                          (.split 1 true
                            (.split 2 true
                              (.split 1 false
                                (.split 2 false
                                  (.leaf leaf_adv320B1Span3p78_0_0)
                                  (.leaf leaf_adv320B1Span3p78_0_1))
                                (.leaf leaf_adv320B1Span3p78_0_2))
                              (.leaf leaf_adv320B1Span3p78_0_3))
                            (.leaf leaf_adv320B1Span3p78_0_4))
                          (.leaf leaf_adv320B1Span3p78_0_5))
                        (.leaf leaf_adv320B1Span3p78_0_6))
                      (.leaf leaf_adv320B1Span3p78_0_7))
                    (.leaf leaf_adv320B1Span3p78_0_8))
                  (.leaf leaf_adv320B1Span3p78_0_9))
                (.leaf leaf_adv320B1Span3p78_0_10))
              (.leaf leaf_adv320B1Span3p78_0_11))
            (.leaf leaf_adv320B1Span3p78_0_12))
          (.leaf leaf_adv320B1Span3p78_0_13))
        (.leaf leaf_adv320B1Span3p78_0_14))
      (.leaf leaf_adv320B1Span3p78_0_15))
    (.leaf leaf_adv320B1Span3p78_0_16)

private theorem support_adv320B1Span3p78_0 : ∀ j, ((model_adv320B1Span3p78_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p78_0_0_valid : leaf_adv320B1Span3p78_0_0.Valid model_adv320B1Span3p78_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p78_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_1_valid : leaf_adv320B1Span3p78_0_1.Valid model_adv320B1Span3p78_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p78_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_2_valid : leaf_adv320B1Span3p78_0_2.Valid model_adv320B1Span3p78_0 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p78_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_3_valid : leaf_adv320B1Span3p78_0_3.Valid model_adv320B1Span3p78_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p78_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_4_valid : leaf_adv320B1Span3p78_0_4.Valid model_adv320B1Span3p78_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p78_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_5_valid : leaf_adv320B1Span3p78_0_5.Valid model_adv320B1Span3p78_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p78_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_6_valid : leaf_adv320B1Span3p78_0_6.Valid model_adv320B1Span3p78_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p78_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_7_valid : leaf_adv320B1Span3p78_0_7.Valid model_adv320B1Span3p78_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p78_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_8_valid : leaf_adv320B1Span3p78_0_8.Valid model_adv320B1Span3p78_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p78_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_9_valid : leaf_adv320B1Span3p78_0_9.Valid model_adv320B1Span3p78_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p78_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_10_valid : leaf_adv320B1Span3p78_0_10.Valid model_adv320B1Span3p78_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p78_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_11_valid : leaf_adv320B1Span3p78_0_11.Valid model_adv320B1Span3p78_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p78_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_12_valid : leaf_adv320B1Span3p78_0_12.Valid model_adv320B1Span3p78_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p78_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_13_valid : leaf_adv320B1Span3p78_0_13.Valid model_adv320B1Span3p78_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p78_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_14_valid : leaf_adv320B1Span3p78_0_14.Valid model_adv320B1Span3p78_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p78_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_15_valid : leaf_adv320B1Span3p78_0_15.Valid model_adv320B1Span3p78_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p78_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_0_16_valid : leaf_adv320B1Span3p78_0_16.Valid model_adv320B1Span3p78_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p78_0_16 (by decide +kernel)

private theorem valid_adv320B1Span3p78_0 : tree_adv320B1Span3p78_0.Valid model_adv320B1Span3p78_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p78_0_0_valid,leaf_adv320B1Span3p78_0_1_valid⟩,leaf_adv320B1Span3p78_0_2_valid⟩,leaf_adv320B1Span3p78_0_3_valid⟩,leaf_adv320B1Span3p78_0_4_valid⟩,leaf_adv320B1Span3p78_0_5_valid⟩,leaf_adv320B1Span3p78_0_6_valid⟩,leaf_adv320B1Span3p78_0_7_valid⟩,leaf_adv320B1Span3p78_0_8_valid⟩,leaf_adv320B1Span3p78_0_9_valid⟩,leaf_adv320B1Span3p78_0_10_valid⟩,leaf_adv320B1Span3p78_0_11_valid⟩,leaf_adv320B1Span3p78_0_12_valid⟩,leaf_adv320B1Span3p78_0_13_valid⟩,leaf_adv320B1Span3p78_0_14_valid⟩,leaf_adv320B1Span3p78_0_15_valid⟩,leaf_adv320B1Span3p78_0_16_valid⟩

theorem middlePrimal_replay_adv320B1Span3p78_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p78_0.orders model_adv320B1Span3p78_0.signs := by
    simpa only [model_adv320B1Span3p78_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p78_0.orders model_adv320B1Span3p78_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p78_0.orders model_adv320B1Span3p78_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p78_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p78_0_0_valid
    · exact cap_adv320B1Span3p78_0_1_valid
    · exact cap_adv320B1Span3p78_0_2_valid
    · exact cap_adv320B1Span3p78_0_3_valid
    · exact cap_adv320B1Span3p78_0_4_valid
    · exact cap_adv320B1Span3p78_0_5_valid
    · exact cap_adv320B1Span3p78_0_6_valid
    · exact cap_adv320B1Span3p78_0_7_valid
    · exact cap_adv320B1Span3p78_0_8_valid
    · exact cap_adv320B1Span3p78_0_9_valid
    · exact cap_adv320B1Span3p78_0_10_valid
    · exact cap_adv320B1Span3p78_0_11_valid
    · exact cap_adv320B1Span3p78_0_12_valid
    · exact cap_adv320B1Span3p78_0_13_valid
    · exact cap_adv320B1Span3p78_0_14_valid
    · exact cap_adv320B1Span3p78_0_15_valid
    · exact cap_adv320B1Span3p78_0_16_valid
    · exact cap_adv320B1Span3p78_0_17_valid
  have hExtra : model_adv320B1Span3p78_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p78_0.extra.bound := by
    simp only [model_adv320B1Span3p78_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p78_0.signs i (model_adv320B1Span3p78_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p78_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p78_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p78_0 valid_adv320B1Span3p78_0
private def cap_adv320B1Span3p78_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_1_3_valid : cap_adv320B1Span3p78_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p78_1_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p78_1_4_valid : cap_adv320B1Span3p78_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p78_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p78_1 : ChartReplay 128 59 16 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1098176129432114965354221361016449090653388884783550694804696750812831926396753830069902425671398183094264112013882766272900991792675228073711378419420162551351187970957286771956476222724720415440235444739952181616580440459605395493754520304084823196339195679848168428984051616417688534867460823358435712078545753046168278303805876347373326588256454811275925031235817503612857510206075369923183407744111557784683990108186483651760383038653985660118957836120231989034449027063884170709898917416207462479121774182756875262527226700841256147208893464950554209365962796053336569580121450083003218713300953302944200320001144641947596421230954683786290486278941214131197703810347180862866719011351939405163134495799419541647947691905812816332430714201586304306251293243471775676812295630757721673516936007567397188084724880827613916321656982226195541381289528373709734879030279747612625247392269887562982110720823328562592565515536021409576564153282538498599707355906821103724643078937715122071768630094868857294719381080438775070908493256153036594653614022519365380590007354022317248404850718657053344670266327216132726725622288933374592685183634576665908395005903982111590225610191107687621448854542321252878288507207049536102133362799787082069827505297000353000397506365623379716725989637287875523129069601556415457233150333471360415067679668212973151542401472056493947379180183179812355791837734441952219438385265109152523683679903753390856274633106873475152358013485587849978814043343753468082016201390116823838268666851025742726 j.val
  caps := ![cap_adv320B1Span3p78_0_7,cap_adv320B1Span3p78_0_1,cap_adv320B1Span3p78_0_0,cap_adv320B1Span3p78_1_3,cap_adv320B1Span3p78_1_4,cap_adv320B1Span3p78_0_5,cap_adv320B1Span3p78_0_6,cap_adv320B1Span3p78_0_8,cap_adv320B1Span3p78_0_10,cap_adv320B1Span3p78_0_13,cap_adv320B1Span3p78_0_16,cap_adv320B1Span3p78_0_17,cap_adv320B1Span3p78_0_11,cap_adv320B1Span3p78_0_12,cap_adv320B1Span3p78_0_15,cap_adv320B1Span3p78_0_14]
  extra := asRow 0 0

private def leaf_adv320B1Span3p78_1_0 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3547009775310725177952400673044019762969661101058277217057201326564757359944066124469731235907564350651152667787755714216577064143901162578458172586857788697335081182995026873098965915058401261988769876162435163487011152635360692919256341188296834 (-408532948560171304101/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_1 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3535224997490140106004946103426491544279925986485787071667759632394412424006822632226077291447971371223831055346989465081434264517418596103512556212773096921677387691678845069356830388821317566724550648411409535710708298858233195730830272917573762 (-81435122673078887637/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_2 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3541658641634476534989991363135314625137599409335714553978930231438792553808571152852291951884610531100423896149819436831890839041251937136649751257756764540142786353706755273813187288253620349924785856168943547494849591260889385870819905807630592 (-101979154433336538723/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_3 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3447997835531186839286796717377804745340517614115869294561975489320489897263592684332887178093931714654190975878811412575134473433252028639893897977275996954696305638241595934406264288828122720550883557559985967525377059409948586812790981391839362 (-1985645371311162147/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_4 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3468734787384953250020253103611830909971849771166842753465239062384373101623340177477758347330675645680643169786503540697880519555008277399258572904529435072302463031017846206419371873713862877780171463721322299502587962832833393173394958741303426 (-49939686442424007/12500000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_5 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3519573787128807706977144923792459875419909501301949976649714239887805536121421108076395681643346057114996669085754249511458887239039731609631459011726321164495269252068559477998211577245614639212430688007408673517394946941001331735681811961548930 (-2026864784579951967/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_6 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3494583631850256902570776817691244827695713035086930044979436513286447897796822670928829857053046716224233753302985192935017464199262774784368324699121437404205524697155963238710059491034858458602799374595611506942327465840069794163180819442548866 (-1006236691566635463/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_7 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3290827525961932885683696182975321721639415485153403607291276256220193019060199192645608593725111654086783991177672591006446197549970181742583697600809730016978557501740065218454401636309871559381114212184012340238740094796115258236010491210346624 (-1895133576872754747/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_8 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3007086320868185197916538071749854597046503573322466099487327857027740893665912881928351116535314184554628582897269401050321580378965519444485871265295824938132282199646421781206904715409448066796825467963018861984587996609837012619466320693710978 (-346346330093891007/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_9 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3335570970730743169067950645937361772129353199598930231069205033762364240932911520441651149217058758510370743220124758384132169138302220348808802162681280954679484584248151594795777396420392338280067510781982350553479480266184984764777882818531458 (-960450304744835091/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_10 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3456278128969460354361536541728629018861828057141486362754081596216739546375440754840745392278147841634909672896368416370111454124724276271546490625965234742891740438580816702209808562564847564626288389699818319364775531183880170356030704460062850 (-1990413858007718247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_11 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3495186982968706699786535586404951003975422201704698654783398449460394968985593765256502588093988385638101328471403348528495456183342868906428695510367521110613786022696333946567947270971342846242903473336301524355612005137949854218703609892192386 (-1006410414389367747/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_1_12 : ReplayLeaf 59 16 := (decodeReplayLeaf 16 3479272281849550636615843258205421860610166669578325910183067649813600590336352246196116749149358019906447996415702521883623319033262096148087375212336501184907277201787780787227682994290746672798707130347160442513374787844656798991167393770504326 (-400731161712201483/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p78_1 : ChartTree 59 16 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.split 2 false
                    (.split 2 true
                      (.split 1 false
                        (.split 1 true
                          (.leaf leaf_adv320B1Span3p78_1_0)
                          (.leaf leaf_adv320B1Span3p78_1_1))
                        (.leaf leaf_adv320B1Span3p78_1_2))
                      (.leaf leaf_adv320B1Span3p78_1_3))
                    (.leaf leaf_adv320B1Span3p78_1_4))
                  (.leaf leaf_adv320B1Span3p78_1_5))
                (.leaf leaf_adv320B1Span3p78_1_6))
              (.leaf leaf_adv320B1Span3p78_1_7))
            (.leaf leaf_adv320B1Span3p78_1_8))
          (.leaf leaf_adv320B1Span3p78_1_9))
        (.leaf leaf_adv320B1Span3p78_1_10))
      (.leaf leaf_adv320B1Span3p78_1_11))
    (.leaf leaf_adv320B1Span3p78_1_12)

private theorem support_adv320B1Span3p78_1 : ∀ j, ((model_adv320B1Span3p78_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p78_1_0_valid : leaf_adv320B1Span3p78_1_0.Valid model_adv320B1Span3p78_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_adv320B1Span3p78_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_1_valid : leaf_adv320B1Span3p78_1_1.Valid model_adv320B1Span3p78_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p78_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_2_valid : leaf_adv320B1Span3p78_1_2.Valid model_adv320B1Span3p78_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p78_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_3_valid : leaf_adv320B1Span3p78_1_3.Valid model_adv320B1Span3p78_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p78_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_4_valid : leaf_adv320B1Span3p78_1_4.Valid model_adv320B1Span3p78_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p78_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_5_valid : leaf_adv320B1Span3p78_1_5.Valid model_adv320B1Span3p78_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p78_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_6_valid : leaf_adv320B1Span3p78_1_6.Valid model_adv320B1Span3p78_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p78_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_7_valid : leaf_adv320B1Span3p78_1_7.Valid model_adv320B1Span3p78_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p78_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_8_valid : leaf_adv320B1Span3p78_1_8.Valid model_adv320B1Span3p78_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p78_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_9_valid : leaf_adv320B1Span3p78_1_9.Valid model_adv320B1Span3p78_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p78_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_10_valid : leaf_adv320B1Span3p78_1_10.Valid model_adv320B1Span3p78_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p78_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_11_valid : leaf_adv320B1Span3p78_1_11.Valid model_adv320B1Span3p78_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p78_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_1_12_valid : leaf_adv320B1Span3p78_1_12.Valid model_adv320B1Span3p78_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p78_1_12 (by decide +kernel)

private theorem valid_adv320B1Span3p78_1 : tree_adv320B1Span3p78_1.Valid model_adv320B1Span3p78_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p78_1_0_valid,leaf_adv320B1Span3p78_1_1_valid⟩,leaf_adv320B1Span3p78_1_2_valid⟩,leaf_adv320B1Span3p78_1_3_valid⟩,leaf_adv320B1Span3p78_1_4_valid⟩,leaf_adv320B1Span3p78_1_5_valid⟩,leaf_adv320B1Span3p78_1_6_valid⟩,leaf_adv320B1Span3p78_1_7_valid⟩,leaf_adv320B1Span3p78_1_8_valid⟩,leaf_adv320B1Span3p78_1_9_valid⟩,leaf_adv320B1Span3p78_1_10_valid⟩,leaf_adv320B1Span3p78_1_11_valid⟩,leaf_adv320B1Span3p78_1_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p78_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p78_1.orders model_adv320B1Span3p78_1.signs := by
    simpa only [model_adv320B1Span3p78_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p78_1.orders model_adv320B1Span3p78_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p78_1.orders model_adv320B1Span3p78_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p78_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p78_0_7_valid
    · exact cap_adv320B1Span3p78_0_1_valid
    · exact cap_adv320B1Span3p78_0_0_valid
    · exact cap_adv320B1Span3p78_1_3_valid
    · exact cap_adv320B1Span3p78_1_4_valid
    · exact cap_adv320B1Span3p78_0_5_valid
    · exact cap_adv320B1Span3p78_0_6_valid
    · exact cap_adv320B1Span3p78_0_8_valid
    · exact cap_adv320B1Span3p78_0_10_valid
    · exact cap_adv320B1Span3p78_0_13_valid
    · exact cap_adv320B1Span3p78_0_16_valid
    · exact cap_adv320B1Span3p78_0_17_valid
    · exact cap_adv320B1Span3p78_0_11_valid
    · exact cap_adv320B1Span3p78_0_12_valid
    · exact cap_adv320B1Span3p78_0_15_valid
    · exact cap_adv320B1Span3p78_0_14_valid
  have hExtra : model_adv320B1Span3p78_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p78_1.extra.bound := by
    simp only [model_adv320B1Span3p78_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p78_1.signs i (model_adv320B1Span3p78_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p78_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p78_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p78_1 valid_adv320B1Span3p78_1
private def model_adv320B1Span3p78_2 : ChartReplay 128 49 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 77619821676711847226045512886193439487496473742227224742397477844998588501125873159619379904003008059555268974046596414167510663091704198367907541325324124337372297929952016485603427294637378503817732432551706181566913648624826652926420834458728418185214289715409519899517126832431785031690173579264544572954295727558800478443480933531813828720097850987160740694121571271877008100434146611036198430264007959623937791114522407702667365456077073659990098950329572006127316046128671346628320621136156407231146111871812585545110137539176591380757207941341498810071237108760234266527003745045924576533743026486847214951947284096821009177155462267130611654250609572374842397828675955528837691563985358005723589776396583635945000949254314556198501188282096290541863101817313207126396443607533073819698560477739684157560488409297564356300770435952782086480647034730730961184157276528960960206566871372228688487924213470572119695263855996865088940644760991973048173992290678722690731183706143177969368856516382242566967211567321600240767429378556828945436791511493263850140009675222172931484501543827909671354690460534858525183649775083370074602676711735294471980720539275432923719869082688111394212409748110060976834096025111334861067734447420878155889715717563842955343192519 j.val
  caps := ![cap_adv320B1Span3p78_0_7,cap_adv320B1Span3p78_0_1,cap_adv320B1Span3p78_0_2,cap_adv320B1Span3p78_0_4,cap_adv320B1Span3p78_0_5,cap_adv320B1Span3p78_0_6,cap_adv320B1Span3p78_0_13,cap_adv320B1Span3p78_0_15,cap_adv320B1Span3p78_0_16,cap_adv320B1Span3p78_0_17]
  extra := asRow 0 0

private def leaf_adv320B1Span3p78_2_0 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3547019699191580098261625628143527358106251011243340298891082514368547965034028335228162036971608646916088691287028925318976176856235790714308897027582372862017063291776230878443297119528497904806158489232749891254266482132398013339731381517005056 (-408534085389137334531/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_1 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3542307809305221488835827031821334145904910008865232127654963827327303849797584998401739099274601315329548318328598940150711870853283571625676736119681474757553178946724284468851938719397935996290965565810178341857637199990162048906146435755593984 (-127497309391250983323/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_2 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3535637112038409627010454986204431537860903087231888279972557190230907914444907282888141031914156706627899203211209863999839266194843028132763938135512144260918706561106984449741624118155404553860277859669063684594004530852965688858635340854292610 (-1018057695713276312193/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_3 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3474311930284772070733349964778899752491630592373420048505635887958048745433698956108966222080363889151562510189806140454446503919069923105196555266725384158037147497714928147725704630186540075191556289460014155340902747271610893063598314703937792 (-2000799201397869669669/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_4 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3516417940922996494111246665565472607102156583004075992434653364861533274426738899841221091891365661637330364365964424216968262445165055100658996003214353401539361473488795326763737287525635689092360327989902340565272374167637916241195171023249664 (-405009473562499126881/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_5 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3201094050124952333501875959447466230141084412366871137319013575380310407652268650944410675006155591143290890100018894270018161522591362012319484256856583352248101265526498342870138689221150753003640540281092061727351621793760150635202489919565952 (-368691512777208179979/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_6 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3277808670579568717675333531056914189913855971986907186164211996429187350898770819779081769625418464434391579494838153311151540794974289788207491073059077440295946494145345817235844122279629305894499277895309365128440790143410369247774580729553026 (-1179772651004499/312500000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_7 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3036861010924709829377177843625287409555325826013103702015841800230543568354842800786645066665318894071256335340059977531977498595383182091699203849580695463286214165884233028143079979911359724560855900252261041549183314064838346333209719495213186 (-437219610872629953/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_8 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3009839429421023534621156095694755132672318126832213248674007646373305091226014111123165243689422342313648509591070657058356417435504327768127670235395529754460372530167871272414280778285855724480699422980592727893889660078390488723634998674858114 (-1733317144548326571/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_9 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3480444003057609365536168911303104705321163362948308670056523852774387175155943948268001630744650371678162930701179905992073009180272594777482398864506234259880700730480982446672520716313411901247439166806754188096712906614043190162931061487865986 (-250541320501333411113/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p78_2_10 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3437821742239464963942953989133859213439334614674771872606390058764398000797638277870311811688712648941069025565058677724073025138982059473088900230020136944399421774160975357138216820430256197006613159436091684517699618887783366630157157417373830 (-1979785104604850429433/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p78_2 : ChartTree 49 10 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 2 false
            (.split 0 false
              (.split 1 false
                (.split 1 true
                  (.split 1 true
                    (.split 1 false
                      (.leaf leaf_adv320B1Span3p78_2_0)
                      (.leaf leaf_adv320B1Span3p78_2_1))
                    (.leaf leaf_adv320B1Span3p78_2_2))
                  (.leaf leaf_adv320B1Span3p78_2_3))
                (.leaf leaf_adv320B1Span3p78_2_4))
              (.leaf leaf_adv320B1Span3p78_2_5))
            (.leaf leaf_adv320B1Span3p78_2_6))
          (.leaf leaf_adv320B1Span3p78_2_7))
        (.leaf leaf_adv320B1Span3p78_2_8))
      (.leaf leaf_adv320B1Span3p78_2_9))
    (.leaf leaf_adv320B1Span3p78_2_10)

private theorem support_adv320B1Span3p78_2 : ∀ j, ((model_adv320B1Span3p78_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p78_2_0_valid : leaf_adv320B1Span3p78_2_0.Valid model_adv320B1Span3p78_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p78_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_1_valid : leaf_adv320B1Span3p78_2_1.Valid model_adv320B1Span3p78_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p78_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_2_valid : leaf_adv320B1Span3p78_2_2.Valid model_adv320B1Span3p78_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 1 true true) leaf_adv320B1Span3p78_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_3_valid : leaf_adv320B1Span3p78_2_3.Valid model_adv320B1Span3p78_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p78_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_4_valid : leaf_adv320B1Span3p78_2_4.Valid model_adv320B1Span3p78_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p78_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_5_valid : leaf_adv320B1Span3p78_2_5.Valid model_adv320B1Span3p78_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p78_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_6_valid : leaf_adv320B1Span3p78_2_6.Valid model_adv320B1Span3p78_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p78_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_7_valid : leaf_adv320B1Span3p78_2_7.Valid model_adv320B1Span3p78_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p78_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_8_valid : leaf_adv320B1Span3p78_2_8.Valid model_adv320B1Span3p78_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p78_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_9_valid : leaf_adv320B1Span3p78_2_9.Valid model_adv320B1Span3p78_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p78_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p78_2_10_valid : leaf_adv320B1Span3p78_2_10.Valid model_adv320B1Span3p78_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p78_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p78_2_10 (by decide +kernel)

private theorem valid_adv320B1Span3p78_2 : tree_adv320B1Span3p78_2.Valid model_adv320B1Span3p78_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p78_2_0_valid,leaf_adv320B1Span3p78_2_1_valid⟩,leaf_adv320B1Span3p78_2_2_valid⟩,leaf_adv320B1Span3p78_2_3_valid⟩,leaf_adv320B1Span3p78_2_4_valid⟩,leaf_adv320B1Span3p78_2_5_valid⟩,leaf_adv320B1Span3p78_2_6_valid⟩,leaf_adv320B1Span3p78_2_7_valid⟩,leaf_adv320B1Span3p78_2_8_valid⟩,leaf_adv320B1Span3p78_2_9_valid⟩,leaf_adv320B1Span3p78_2_10_valid⟩

theorem middlePrimal_replay_adv320B1Span3p78_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p78_2.orders model_adv320B1Span3p78_2.signs := by
    simpa only [model_adv320B1Span3p78_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p78_2.orders model_adv320B1Span3p78_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p78_2.orders model_adv320B1Span3p78_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p78_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p78_0_7_valid
    · exact cap_adv320B1Span3p78_0_1_valid
    · exact cap_adv320B1Span3p78_0_2_valid
    · exact cap_adv320B1Span3p78_0_4_valid
    · exact cap_adv320B1Span3p78_0_5_valid
    · exact cap_adv320B1Span3p78_0_6_valid
    · exact cap_adv320B1Span3p78_0_13_valid
    · exact cap_adv320B1Span3p78_0_15_valid
    · exact cap_adv320B1Span3p78_0_16_valid
    · exact cap_adv320B1Span3p78_0_17_valid
  have hExtra : model_adv320B1Span3p78_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p78_2.extra.bound := by
    simp only [model_adv320B1Span3p78_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p78_2.signs i (model_adv320B1Span3p78_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p78_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p78_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p78_2 valid_adv320B1Span3p78_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p78_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p78_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p78_2 p ha hb X h

#print axioms solution
