-- Prove2me | solution 1 for Hlawka320.advB1Span3p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:16:38.278329+00:00
-- url     : https://prove2.me/submissions/00378108-0955-4428-a47f-0a9e8fccfdfa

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
private def cap_adv320B1Span3p17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_0_valid : cap_adv320B1Span3p17_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_1_valid : cap_adv320B1Span3p17_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_2_valid : cap_adv320B1Span3p17_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1758297070713/2000000000000:ℚ),(7604103/25000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_3_valid : cap_adv320B1Span3p17_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_4_valid : cap_adv320B1Span3p17_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7159076458453/10000000000000:ℚ),(6522733/12500000:ℚ),(1078253/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_5_valid : cap_adv320B1Span3p17_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8571662808453/10000000000000:ℚ),(30230121/100000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_6_valid : cap_adv320B1Span3p17_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6980152895301/10000000000000:ℚ),(51943549/100000000:ℚ),(8950141/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_7_valid : cap_adv320B1Span3p17_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_8_valid : cap_adv320B1Span3p17_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_9_valid : cap_adv320B1Span3p17_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_10_valid : cap_adv320B1Span3p17_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_0_11_valid : cap_adv320B1Span3p17_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p17_0 : ChartReplay 128 83 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2899243657828818984604880480090854491073995063348957559530841772015843618244744148708216026419061631592920610034533610481712956249521764470622875468478730352554183722913654277499591250134959833253685887420507703102692394284763428686521492897692825259558868617175209420457229633116235013499126717450177195000363870130657693911427458374543320745597411209523066630451678545446460006930715638704753440093645297960934541642635032264689940977727505485244580217240840510634407214207818334695027165575068035023359223440781943373219853230779257041849495042334656826444111445087993890601771705260803622581349093458899673752569804041353061070059616535521433561129302495901424545974503997684112769431575616388081262468116538875942228030213062732163622750466851018335874057278294368269967376813401257200282928610731430968008913530338174555494018156266396846216843554825622816413971850939577905049861172248640551227951358841597891606358449278231441128613019034642689711297714375850070794799880318156687851987905003477031489455625352298464794721736213966417854920263081255004830635720816509396189701423658258925405453475889832412522400679270447083513198895877021129788332593016713282118659696902501218815102533516373558417314286642830652128356303332170561389011282380318730247339448112960151057137916290116611841117094135197804502250206073635970006287255838590920528256696350018686882218482243822886592220236784464721509645864048474954108836598703789094736603825515560400706621791898754448372124933888224793653034662978090129637649877655454579095803837680783344154312009963430266133123847214499735735087352422000910260182461838869520327138492433124804294741800805748022854529836430346225026680816773168036943410850843739332441765509631458282546973169460801729584536318806988083294795964372559842929901660232214128398516868057115097246625537167698754675675931628515990816630631377986536379246565589449014976184293035816398988690784360276502349890280080147460092767129417215176484358969383317181187300917674096201456045094896352206100054189266706571773989040512438245674050060305249878340386512901772562665351756892665286105507007480951778943066786675508618647773722 j.val
  caps := ![cap_adv320B1Span3p17_0_0,cap_adv320B1Span3p17_0_1,cap_adv320B1Span3p17_0_2,cap_adv320B1Span3p17_0_3,cap_adv320B1Span3p17_0_4,cap_adv320B1Span3p17_0_5,cap_adv320B1Span3p17_0_6,cap_adv320B1Span3p17_0_7,cap_adv320B1Span3p17_0_8,cap_adv320B1Span3p17_0_9,cap_adv320B1Span3p17_0_10,cap_adv320B1Span3p17_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_0_0 : ReplayLeaf 83 12 := (decodeReplayLeaf 11 1382645668829203633879373145287462258649651083539202456504824770369409543192221664119774433455113695579076892500868723475005053466048371978859848776198218809170687394048 (-2031035534103047169861/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_1 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3192895986849040491063008217603290862619694873373458284671505948359403976486597871651574284092232085610462508423662883744693639372226278848985473804682333185253671953337255541181104687254456673233243623608584446155168476201632315789896202588487938 (-2034894566685862197/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_2 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3183526072130412748371561357891308950230392243387182111235529247231908645766297692977495630349628127803863020221196500319116772576707016763906880371346087714484097501260283031611751881053981130193099645217639966543249709743564247050080420729422080 (-20335737533968977/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_3 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3024367131444278051914392943087378523385022174441225909457501299441834161919020534954304467983055364769912106776494374836262309067919236625897509276537600387461462417753173939449076190593393353041065005835607809731220464609596383968888495023464578 (-2030976711513009129/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_4 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3077632480986828360411664409954171101717935899239906315921170673052637635908712000675134895930733209804208359278114054362638683819894343712792328616971194937769369571918414440227149879725481468910258667509915765763649830715981229604706495978766597 (-405907832420671856361/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_5 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3039238366445482369949487605068701912906270674859118399248980023812630335391176942147022670325492493195617913213962719733217105819079432799029283034748110505867611573851417143877870130622381693078562338674462312259913631245185097996107821143523590 (-100878482902441089189/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_6 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3042281247109905662141404938700141874625891265623844909597299936487950953511136563347360172336974144257433864997945614723153130749596048108186463172468302333411151813723362236017773166252127330328257488268492760936203541691118940309686936553095431 (-2021646111898738719969/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_7 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3039047859189380480626281683719760466357969586707067005100234695899095834951574361869419354563788497193778595209875268963581735970685337241420849358753678170535415777584091184688739973903421738124326334497746578359951602323887151173654082465542404 (-252211621225306556421/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_8 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 3037669507674696495150328498052287856550927484253363165989734391792368257203470899945568847711907645624650156078962381135151828021936283312860466018914083850922911030603102544896071055167810306394713638222789241872783276718615278972362730080506116 (-505159425843587522409/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_9 : ReplayLeaf 83 12 := (decodeReplayLeaf 11 2486383127807332967407625468575762270679103640815273079462479192340424982521060709834542081398802813368352824394899020470679200714918914585628432848433019732213606088968 (-505515359261479171113/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_10 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 1047027150940476246270287453486558396450293000561288640405575636821968160991647286092258811709883691271352143721487241929770532910520687234484111255839142067839263816673228607334828591745047340207591449201743311976141984737495244535342651454750976 (-61394106025322552877/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_11 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 1772381184324589600415026458097685094938215649759411917954860371436634764051150032240352859130491632573592054272904595246499255129675851749776102294981236390533246165860856056694262753317931661420181882918579186979882217869180862182787966031855872 (-1980604302717504066333/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_12 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 2896247224910709016156462086968422165509809056664360708424526674872322737559662624006555271246266606613781487215322283709152941857946483378131241523989609092253719898934722651064160998690588970414796787725176580347120213514630119693815569665196290 (-1962434359480991590311/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_13 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 2521107624126270635429641334342926917240005730647291593316441658315647551287699795509461773417629050172865802755250078883194079791560578191714812195918773363687784997633075838806687463049111003531402307608864760477438746972063035546697557069758722 (-63656928599041007991/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_14 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 965834750418730499170538748953793953185001882099008631854877514613282613407322499553434425457151521472376882885169042459465851455642741596261564686547169597556449169524511547121461609571782622239911772980167182114648052667597363472630646747897986 (-61362054492631073139/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_15 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 1766631871208358886220892327161392212938441707999447938741211739296407941095354704457869354632959254808330374954825226650775889400905470629674407673399359329411845332940220203431466777732322558526517218431664970984453917725925709945559338472145162 (-396115038901308583941/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_16 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 2885605594814459920595453169222772544527693404519701700557466714466969110022916953549274118465757115543775460357043377251320233951109683142025207448276738208877891125555912586462313006146786631925426397931865639098456521074661256881339171619086465 (-392757351491839653/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_17 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 2490877347193005841987019014620404607587937370151155284234904259067050436453609960649694862980471725637788298441297889336188968947563074764309369884711794998607368341682409518320367106506770634046079685396179365829220459012822886075667200976384266 (-2036304473777719570311/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_18 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 1220689908613792903214687378072189022897231811676512873103184406902921912776119875395612090420782257297549609718654355337553845387227663420322079650573186549998645274895322979658387237500732159036001878699443684020672399547937808613038377382191234 (-496827824344900476153/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_0_19 : ReplayLeaf 83 12 := (decodeReplayLeaf 16 2002133872872997113951115342497825957724348690528043206920546122936350553930261960325405002244415835483463840273402983977427488847176481367411163261631765395983293014139441619582886966232087551395177849539810991816274481408076002165927962153812234 (-63748931343387372171/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_0 : ChartTree 83 12 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_0_0)
          (.leaf leaf_adv320B1Span3p17_0_1))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_0_2)
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.leaf leaf_adv320B1Span3p17_0_3)
                (.leaf leaf_adv320B1Span3p17_0_4))
              (.split 0 false
                (.leaf leaf_adv320B1Span3p17_0_5)
                (.leaf leaf_adv320B1Span3p17_0_6)))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B1Span3p17_0_7)
                (.leaf leaf_adv320B1Span3p17_0_8))
              (.leaf leaf_adv320B1Span3p17_0_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p17_0_10)
          (.leaf leaf_adv320B1Span3p17_0_11))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p17_0_12)
          (.leaf leaf_adv320B1Span3p17_0_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_0_14)
          (.leaf leaf_adv320B1Span3p17_0_15))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_0_16)
          (.leaf leaf_adv320B1Span3p17_0_17)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p17_0_18)
        (.leaf leaf_adv320B1Span3p17_0_19)))

private theorem support_adv320B1Span3p17_0 : ∀ j, ((model_adv320B1Span3p17_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_0_0_valid : leaf_adv320B1Span3p17_0_0.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p17_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_1_valid : leaf_adv320B1Span3p17_0_1.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p17_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_2_valid : leaf_adv320B1Span3p17_0_2.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p17_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_3_valid : leaf_adv320B1Span3p17_0_3.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p17_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_4_valid : leaf_adv320B1Span3p17_0_4.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p17_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_5_valid : leaf_adv320B1Span3p17_0_5.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p17_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_6_valid : leaf_adv320B1Span3p17_0_6.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p17_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_7_valid : leaf_adv320B1Span3p17_0_7.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p17_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_8_valid : leaf_adv320B1Span3p17_0_8.Valid model_adv320B1Span3p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p17_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_9_valid : leaf_adv320B1Span3p17_0_9.Valid model_adv320B1Span3p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p17_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_10_valid : leaf_adv320B1Span3p17_0_10.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p17_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_11_valid : leaf_adv320B1Span3p17_0_11.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p17_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_12_valid : leaf_adv320B1Span3p17_0_12.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p17_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_13_valid : leaf_adv320B1Span3p17_0_13.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p17_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_14_valid : leaf_adv320B1Span3p17_0_14.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p17_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_15_valid : leaf_adv320B1Span3p17_0_15.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p17_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_16_valid : leaf_adv320B1Span3p17_0_16.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p17_0_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_17_valid : leaf_adv320B1Span3p17_0_17.Valid model_adv320B1Span3p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p17_0_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_18_valid : leaf_adv320B1Span3p17_0_18.Valid model_adv320B1Span3p17_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p17_0_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_0_19_valid : leaf_adv320B1Span3p17_0_19.Valid model_adv320B1Span3p17_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_adv320B1Span3p17_0_19 (by decide +kernel)

private theorem valid_adv320B1Span3p17_0 : tree_adv320B1Span3p17_0.Valid model_adv320B1Span3p17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p17_0_0_valid,leaf_adv320B1Span3p17_0_1_valid⟩,⟨leaf_adv320B1Span3p17_0_2_valid,⟨⟨⟨leaf_adv320B1Span3p17_0_3_valid,leaf_adv320B1Span3p17_0_4_valid⟩,⟨leaf_adv320B1Span3p17_0_5_valid,leaf_adv320B1Span3p17_0_6_valid⟩⟩,⟨⟨leaf_adv320B1Span3p17_0_7_valid,leaf_adv320B1Span3p17_0_8_valid⟩,leaf_adv320B1Span3p17_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B1Span3p17_0_10_valid,leaf_adv320B1Span3p17_0_11_valid⟩,⟨leaf_adv320B1Span3p17_0_12_valid,leaf_adv320B1Span3p17_0_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p17_0_14_valid,leaf_adv320B1Span3p17_0_15_valid⟩,⟨leaf_adv320B1Span3p17_0_16_valid,leaf_adv320B1Span3p17_0_17_valid⟩⟩,⟨leaf_adv320B1Span3p17_0_18_valid,leaf_adv320B1Span3p17_0_19_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p17_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_0.orders model_adv320B1Span3p17_0.signs := by
    simpa only [model_adv320B1Span3p17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_0.orders model_adv320B1Span3p17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_0.orders model_adv320B1Span3p17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p17_0_0_valid
    · exact cap_adv320B1Span3p17_0_1_valid
    · exact cap_adv320B1Span3p17_0_2_valid
    · exact cap_adv320B1Span3p17_0_3_valid
    · exact cap_adv320B1Span3p17_0_4_valid
    · exact cap_adv320B1Span3p17_0_5_valid
    · exact cap_adv320B1Span3p17_0_6_valid
    · exact cap_adv320B1Span3p17_0_7_valid
    · exact cap_adv320B1Span3p17_0_8_valid
    · exact cap_adv320B1Span3p17_0_9_valid
    · exact cap_adv320B1Span3p17_0_10_valid
    · exact cap_adv320B1Span3p17_0_11_valid
  have hExtra : model_adv320B1Span3p17_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_0.extra.bound := by
    simp only [model_adv320B1Span3p17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_0.signs i (model_adv320B1Span3p17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_0 valid_adv320B1Span3p17_0

private def model_adv320B1Span3p17_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 170661568810572147515892292899704599139447254708061781447755387748523554274971 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 15161222687468186923731541638443057221262484062707954377387958324859782347922160095036329083834865149521742717842188092920187238425025191475890572212578913387792677671942136314150895616 (-1014378712698592236651/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_1 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p17_1_0

private theorem support_adv320B1Span3p17_1 : ∀ j, ((model_adv320B1Span3p17_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_1_0_valid : leaf_adv320B1Span3p17_1_0.Valid model_adv320B1Span3p17_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p17_1_0 (by decide +kernel)

private theorem valid_adv320B1Span3p17_1 : tree_adv320B1Span3p17_1.Valid model_adv320B1Span3p17_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p17_1_0_valid

theorem middlePrimal_replay_adv320B1Span3p17_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_1.orders model_adv320B1Span3p17_1.signs := by
    simpa only [model_adv320B1Span3p17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_1.orders model_adv320B1Span3p17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_1.orders model_adv320B1Span3p17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p17_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_1.extra.bound := by
    simp only [model_adv320B1Span3p17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_1.signs i (model_adv320B1Span3p17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_1 valid_adv320B1Span3p17_1
private def cap_adv320B1Span3p17_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_2_3_valid : cap_adv320B1Span3p17_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p17_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_2_6_valid : cap_adv320B1Span3p17_2_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_2_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p17_2 : ChartReplay 128 28 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 24104701773368062062632046206196902586609862739109914325060454378072369004382929056214212457802802645504971698913782936996082442245319768560070334675436397865859743006680937310674344463834577053888821203046751272807168211024801919157905519944734698768140411525545469750193890161238784730664594406805463519416515267982494182428827696296238734111537169045403773442603294531692897784769693400488078456169117173081275578847882074156432207457883981527202701222763854345735882889401018677350256962222924537946378208009807497253123827129651590140424442333431463457613568059518712185052218595969701386575057845998716452583186095773352255039638090814319889070641762690885794618772901312912819341920226595175645512473375150654751769499 j.val
  caps := ![cap_adv320B1Span3p17_0_0,cap_adv320B1Span3p17_0_2,cap_adv320B1Span3p17_0_11,cap_adv320B1Span3p17_2_3,cap_adv320B1Span3p17_0_9,cap_adv320B1Span3p17_0_10,cap_adv320B1Span3p17_2_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_2_0 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 813604293479260939615244125620518212735082233547782049372505871202679846023469009658690067956097161942352535005007178768172607875586151565452141993893029856188355395214346790141079736020341009747633699938339577542654476207838634964801925303992832 (-994450575826480791/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_2_1 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 710894158288748237061980666845173459459683521009599172886676950714197114509112965414829889533028204845392168852005446020352807621168170741756864925601987151591168542765707071832435683451181462156169968031605309521579276005708176298403052465275013 (-1007827789452177813/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_2_2 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 432598350715908069280881774099705788407170453333781325605568577145313653124404117962252268171258417201072755929875528627767378646928118434212955128754590181343284876663165288563464791553583244059874927723809838724447440365617161479200732148888066 (-248114576670438476493/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_2_3 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 789155080871577039076162869426157462395220264447826219011728320564957640213525431513876308146810494275697639171671136436745502223610310307106764421400637086909134787460642882694114359472803055309886182471417649947754090563816630187976041295958149 (-1944780481491623788731/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_2_4 : ReplayLeaf 28 7 := (decodeReplayLeaf 16 760560160524907872749946022239708688984274585464075020900625321474953198118761387967925843703557494895573075483790007665505155505555602389325324328440646807352613416832159367394281175592561979292195896986741491415962062224983625460517812605665797 (-127404123732540487263/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_2 : ChartTree 28 7 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv320B1Span3p17_2_0)
      (.leaf leaf_adv320B1Span3p17_2_1))
    (.split 2 false
      (.leaf leaf_adv320B1Span3p17_2_2)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p17_2_3)
        (.leaf leaf_adv320B1Span3p17_2_4)))

private theorem support_adv320B1Span3p17_2 : ∀ j, ((model_adv320B1Span3p17_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_2_0_valid : leaf_adv320B1Span3p17_2_0.Valid model_adv320B1Span3p17_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p17_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_2_1_valid : leaf_adv320B1Span3p17_2_1.Valid model_adv320B1Span3p17_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p17_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_2_2_valid : leaf_adv320B1Span3p17_2_2.Valid model_adv320B1Span3p17_2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p17_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_2_3_valid : leaf_adv320B1Span3p17_2_3.Valid model_adv320B1Span3p17_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p17_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_2_4_valid : leaf_adv320B1Span3p17_2_4.Valid model_adv320B1Span3p17_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true) leaf_adv320B1Span3p17_2_4 (by decide +kernel)

private theorem valid_adv320B1Span3p17_2 : tree_adv320B1Span3p17_2.Valid model_adv320B1Span3p17_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p17_2_0_valid,leaf_adv320B1Span3p17_2_1_valid⟩,⟨leaf_adv320B1Span3p17_2_2_valid,⟨leaf_adv320B1Span3p17_2_3_valid,leaf_adv320B1Span3p17_2_4_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p17_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_2.orders model_adv320B1Span3p17_2.signs := by
    simpa only [model_adv320B1Span3p17_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_2.orders model_adv320B1Span3p17_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_2.orders model_adv320B1Span3p17_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p17_0_0_valid
    · exact cap_adv320B1Span3p17_0_2_valid
    · exact cap_adv320B1Span3p17_0_11_valid
    · exact cap_adv320B1Span3p17_2_3_valid
    · exact cap_adv320B1Span3p17_0_9_valid
    · exact cap_adv320B1Span3p17_0_10_valid
    · exact cap_adv320B1Span3p17_2_6_valid
  have hExtra : model_adv320B1Span3p17_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_2.extra.bound := by
    simp only [model_adv320B1Span3p17_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_2.signs i (model_adv320B1Span3p17_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_2 valid_adv320B1Span3p17_2
private def cap_adv320B1Span3p17_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p17_3_1_valid : cap_adv320B1Span3p17_3_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p17_3_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p17_3 : ChartReplay 128 21 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1671415972198227783299469370928504445293000689328170296317113971732464727830502439646964725405796504977846848606694649130856881106465979390327367876764476611133991096988758952549286227066900282861964824573776011259912378040999012437002425386786045141592650496794829003236123781691760174646193812043866147086055095028554341301082581265074295466926938965014474447722885696143891024138786349275822560066525235497506165094157317706506637873716716365619772853160645250364360890824858416531257809963024544562926842178519265237912002527903112920879291 j.val
  caps := ![cap_adv320B1Span3p17_2_3,cap_adv320B1Span3p17_3_1,cap_adv320B1Span3p17_0_0,cap_adv320B1Span3p17_2_6,cap_adv320B1Span3p17_0_2,cap_adv320B1Span3p17_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_3_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 1089596354159403021293663113420729500539364207746718292947894935248872002159817059185308408604620253647905611327149553849615539379998632004573680104225672473239383980475982246933333504821065527687346472150498125907527117636783363210503075669717121 (-252020056721270987439/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_3_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 151962330546440807366183958547720333228705500100612640158232431444373638319789463565689951077397268458683553707508741272460347619560905934401634908537198279855475590473969352130211057994567623014560765705398036244563589726418528748544675882582145 (-102127825282281404721/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_3_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 1322315866332607453461133214572445583037750145362330374598156836829276030988996350355074520183920091341865153213305514793891555420279204341939221182139599511106229216928194374119428993618358420707371775650059097126615323622471489611852285319422211 (-504817131803324191773/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_3_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 1642461278551182073083959795745965524728032683817993490106722600322994530913314492443089880413577042035594487008351900129829081414615164567220650879238099637270240395073973187104441268652520093274179201626159212542867649025368964300614856991801861 (-507787936880144481/125000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_3 : ChartTree 21 6 :=
  .split 1 true
    (.split 0 false
      (.leaf leaf_adv320B1Span3p17_3_0)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p17_3_1)
        (.leaf leaf_adv320B1Span3p17_3_2)))
    (.leaf leaf_adv320B1Span3p17_3_3)

private theorem support_adv320B1Span3p17_3 : ∀ j, ((model_adv320B1Span3p17_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_3_0_valid : leaf_adv320B1Span3p17_3_0.Valid model_adv320B1Span3p17_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p17_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_3_1_valid : leaf_adv320B1Span3p17_3_1.Valid model_adv320B1Span3p17_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p17_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_3_2_valid : leaf_adv320B1Span3p17_3_2.Valid model_adv320B1Span3p17_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p17_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_3_3_valid : leaf_adv320B1Span3p17_3_3.Valid model_adv320B1Span3p17_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p17_3_3 (by decide +kernel)

private theorem valid_adv320B1Span3p17_3 : tree_adv320B1Span3p17_3.Valid model_adv320B1Span3p17_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p17_3_0_valid,⟨leaf_adv320B1Span3p17_3_1_valid,leaf_adv320B1Span3p17_3_2_valid⟩⟩,leaf_adv320B1Span3p17_3_3_valid⟩

theorem middlePrimal_replay_adv320B1Span3p17_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_3.orders model_adv320B1Span3p17_3.signs := by
    simpa only [model_adv320B1Span3p17_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_3.orders model_adv320B1Span3p17_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_3.orders model_adv320B1Span3p17_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p17_2_3_valid
    · exact cap_adv320B1Span3p17_3_1_valid
    · exact cap_adv320B1Span3p17_0_0_valid
    · exact cap_adv320B1Span3p17_2_6_valid
    · exact cap_adv320B1Span3p17_0_2_valid
    · exact cap_adv320B1Span3p17_0_11_valid
  have hExtra : model_adv320B1Span3p17_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_3.extra.bound := by
    simp only [model_adv320B1Span3p17_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_3.signs i (model_adv320B1Span3p17_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_3 valid_adv320B1Span3p17_3

private def model_adv320B1Span3p17_4 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172522110467718770459249812659874720058016860192242585749109661893997504707928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 1070420941888706935055095656366877052956013688918770962491860612555432150709155836534412308426244852793968703832334023559519057330954561904467240512729352785510412765608375208887474296940801662931436172305543280333905630229919550215801667513683968 (-1017742071537451041423/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_4 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p17_4_0

private theorem support_adv320B1Span3p17_4 : ∀ j, ((model_adv320B1Span3p17_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_4_0_valid : leaf_adv320B1Span3p17_4_0.Valid model_adv320B1Span3p17_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p17_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p17_4 : tree_adv320B1Span3p17_4.Valid model_adv320B1Span3p17_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p17_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p17_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_4.orders model_adv320B1Span3p17_4.signs := by
    simpa only [model_adv320B1Span3p17_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_4.orders model_adv320B1Span3p17_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_4.orders model_adv320B1Span3p17_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p17_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_4.extra.bound := by
    simp only [model_adv320B1Span3p17_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_4.signs i (model_adv320B1Span3p17_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_4 valid_adv320B1Span3p17_4

private def model_adv320B1Span3p17_5 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172544475652690033289958903137079516999374443508816369549272324501485386766796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 835730093761056548434469575936808375986989664916762525260630666821137471953449447999851827319700075366690630734682082423413489200553005487121735716275920509617485634285088142335108097370014876091339914676710991946079758503966281209018460581969920 (-245554501151554333527/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_5 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p17_5_0

private theorem support_adv320B1Span3p17_5 : ∀ j, ((model_adv320B1Span3p17_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_5_0_valid : leaf_adv320B1Span3p17_5_0.Valid model_adv320B1Span3p17_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p17_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p17_5 : tree_adv320B1Span3p17_5.Valid model_adv320B1Span3p17_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p17_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p17_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_5.orders model_adv320B1Span3p17_5.signs := by
    simpa only [model_adv320B1Span3p17_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_5.orders model_adv320B1Span3p17_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_5.orders model_adv320B1Span3p17_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p17_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_5.extra.bound := by
    simp only [model_adv320B1Span3p17_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_5.signs i (model_adv320B1Span3p17_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_5 valid_adv320B1Span3p17_5
private def model_adv320B1Span3p17_6 : ChartReplay 128 92 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 105949852153852194341100256980658734430724596408068517347212103833338164772944675355337735588940047277134503048539766667240950088465648307714470323223254381311601944585346497513829315455481977845838167290674827667212965528677091931242877178178116962562987565722123127175343612896464361218409532330606665945998266068277535088613364619841917576548525023239286323251909986564759099109125501516116895575667451803343325189548348904236510144894759928638142274335906927601033352067577928408274209517074492706820621807421457814826043365795041626632766883904438948356002164146734285396723512525738104501312384616119172217424310069854189333926349941849283363723186501578413469951116812232883555123497463987299431491097521241568569067366816421438222368033825154032570576909601549360681488761631061953389142684582949798244648076546794793627349333403080879850146510968423035360604431558281148776356223770584802912634018347626979332100713768924566752524347087011871069581151379061971091868020090331663643406518424855473476690725537014916705464650576613894981791494789126201597224223079171544622411233754511284163355725160341030154329050119244231650184977727337106020322266911983845439839681507203895385984311968242772175036547220893480168941766904670227316616399504838100635592069352855057655017631097178990199553344863364208320965294782332745167557311778493653645926149042849993146471550673592519669016369062410760854535544351411848479292580149509071520784784583581632408520198823171595771806093288470280664050956314338096634175248478719514025709356228024180224304445027865969787561447408842858441742614506329397724935089705695399195068950594584024270403398378489557820814523891129080923857946494623774979196201495150305581588620330896536177554395275237851235290505114882499196271507798957552490491343363108891881009685548288359142467565692384513248936262156160079287739824377776125223402147158085370157406797595855746078215222931634342737826945682017291401790006705068746865186682668654319412599400547961614382757172913871705425698085374467378368451712756214336276307549675899892358652935842796192792920837833239399896492657735767003830461797273422118315931963866485816333431741538803002162382096254775815317193568235344247752477782000406409772902406832626850372822206000210421653759620362359448346859987326360512880729940319057792380937317101466460031199474829072383062412708592235100380723015 j.val
  caps := ![cap_adv320B1Span3p17_0_0,cap_adv320B1Span3p17_0_2,cap_adv320B1Span3p17_0_9,cap_adv320B1Span3p17_0_10,cap_adv320B1Span3p17_0_1,cap_adv320B1Span3p17_3_1,cap_adv320B1Span3p17_2_6,cap_adv320B1Span3p17_0_11,cap_adv320B1Span3p17_2_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_6_0 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 258643112050144237470076778036445953231561168174059337849028905904775116989676202291281868489007562592199302243485907881943825982085396918654787964701520803016230845718491219553298079243627049281500546367688451624052464035860090619953624324997376 (-1016975095194634130181/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_1 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 344782293685420170632027236932990344497013127760506157176311904439948219377725460123196533301617457219910668022484759785803724534027981799699951185623326389275196952770205432933497233902577130463534150766460232290892275593269886028138400718668032 (-203841179601383975163/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_2 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 636818144076631112172776433156724608185422926188962905955500243161296263071385183781124106620393123806085831208054102996772644218623805384144986884180826961980781045657583693339040054519806416139483156257435744970023506419169705783424454195953792 (-400474494684208476777/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_3 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 723516397047013838915482811534949724565553073315337683435210408376720910429719504800017459875198579923813212794414850819085854823831080613428721858753115965048508424712061430141098082616355408009570948524120182613881549007181572919500855274729600 (-400847349364170823737/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_4 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 636818144076631112172782216737312042614856677963871741033364386734107671785572958273517793928623456341153094008778583285225527119269666034712923406432333286602605291781759245384299576137353104881217347943899432485390151579516611249586631119224960 (-250296559043394138561/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_5 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1272933853789268013168768360477654405827917606081280047061139814820870139581267480531494345179370803107621663740223633734439237248634198635430613449378048806866672981254646422173956225427762478269511014118427127652992649575697676584403777507930241 (-987315582078645517449/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_6 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 434176612428921650460699969639876402336022357803851972298243457990418694781504510687213492698486827967067809657845830563754031319570157765338694421074121529813770376571616475157144085926570021035264820234235608530372161934220697176098837743583362 (-1977862065373918268847/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_7 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 844488660953300778087973534750092542155114074474192197580837077199339923747889825141850301350783758074091879524836447329836052089660380171027739839877973814081993162778541333156197598641825301273926901764037234464547709514303471952157427131187457 (-2040514750595409293421/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_8 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1998847948291880583791308597442974784480832521166357091541010323740475372770010029099777861447592044325926863050462082635762209622529243015620807236479640518620030402500882205766790376167844057584063208926521423506595913484433667595817653428150531 (-63706649990554874019/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_9 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1634584790690068372042619065091420540950094695336206136169706206093763029776132907417483414221951725479489162126800857399764265123069927883291458811553243366927524397223789337990302483891517389758411115326232739774553104888098969408144453602083078 (-20049304047566511/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_10 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 471092381286021401870241400207443611132073565094309799622599263405931417163379341809111294392273699063811715914448669613170250593295615514405402132045564831694618391335451718831568010405425187224010410662399361033404694366846933538766717075992704 (-1983361879763726458179/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_11 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1079417265470573450064568951114183674653742093412781822000324255866735225308770104360534318649475576012488381015923141422281444791407645854646568765584914662862211558485367286413277605560096178669916176482400788230937098708642434624868243849228547 (-2031816709448910493707/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_12 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1692976176327895298032663213768806809176752388588411591562465487704321759766059986884561866837926798705807535800457196210755635569940276366948333070896301477145488298804318351876742059029000649627778948992967595666745250379117974575387155017097476 (-1015034770533067600431/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_13 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 2882759290341150096035469159699263357478032551965537301603866244240312031293163562581157626575583686739330977978428850863889306611948017829582136923454927362436853016914711900774470721998298457600391832395700643170322881473587388509788442847944834 (-2033552974621792203/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_14 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 2433401511193131214816082671798736917201923631341346933540658395715668261455583952895379335243817132600690621462023923239454770205916146082994269928448802450755480411376770892418741740743843951876899911164326492313056373186290393434116746278830595 (-1003217147314168797/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_15 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1271273492148549662175118895701583935234573468155061254075985317368384799790013434730281295640324941484329011247876449904205859322981867158923156276928705118307819365426889404993230632049744542170340682165450831792872633634643943031888441867133061 (-2036628349962856041/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_16 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 2132570784187334151110019783466247779187872252925371497817102147860538894303039651771538054078785792126796634257777311901425492023543136059729222255449925290300142403252596594545582756882289976608091014643290675570962274448469467086953093119259139 (-2040652117437628030257/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_6_17 : ReplayLeaf 92 9 := (decodeReplayLeaf 16 1070099913459466340300753518311449495895216199655133938067598500698593885380699692947857773481754968452873139804432151729224104320246062026019994394214295721237670217813560183133611740728767766005505660608790210609842716306506024130963633497932291 (-2036455001439022919103/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_6 : ChartTree 92 9 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p17_6_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span3p17_6_1)
              (.leaf leaf_adv320B1Span3p17_6_2))
            (.split 2 true
              (.leaf leaf_adv320B1Span3p17_6_3)
              (.leaf leaf_adv320B1Span3p17_6_4))))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p17_6_5)
          (.leaf leaf_adv320B1Span3p17_6_6)))
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_adv320B1Span3p17_6_7)
            (.leaf leaf_adv320B1Span3p17_6_8))
          (.leaf leaf_adv320B1Span3p17_6_9))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p17_6_10)
          (.leaf leaf_adv320B1Span3p17_6_11))))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv320B1Span3p17_6_12)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p17_6_13)
          (.leaf leaf_adv320B1Span3p17_6_14)))
      (.split 1 false
        (.leaf leaf_adv320B1Span3p17_6_15)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p17_6_16)
          (.leaf leaf_adv320B1Span3p17_6_17))))

private theorem support_adv320B1Span3p17_6 : ∀ j, ((model_adv320B1Span3p17_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_6_0_valid : leaf_adv320B1Span3p17_6_0.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p17_6_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_1_valid : leaf_adv320B1Span3p17_6_1.Valid model_adv320B1Span3p17_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p17_6_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_2_valid : leaf_adv320B1Span3p17_6_2.Valid model_adv320B1Span3p17_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p17_6_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_3_valid : leaf_adv320B1Span3p17_6_3.Valid model_adv320B1Span3p17_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p17_6_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_4_valid : leaf_adv320B1Span3p17_6_4.Valid model_adv320B1Span3p17_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p17_6_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_5_valid : leaf_adv320B1Span3p17_6_5.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p17_6_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_6_valid : leaf_adv320B1Span3p17_6_6.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p17_6_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_7_valid : leaf_adv320B1Span3p17_6_7.Valid model_adv320B1Span3p17_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_adv320B1Span3p17_6_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_8_valid : leaf_adv320B1Span3p17_6_8.Valid model_adv320B1Span3p17_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p17_6_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_9_valid : leaf_adv320B1Span3p17_6_9.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p17_6_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_10_valid : leaf_adv320B1Span3p17_6_10.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B1Span3p17_6_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_11_valid : leaf_adv320B1Span3p17_6_11.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p17_6_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_12_valid : leaf_adv320B1Span3p17_6_12.Valid model_adv320B1Span3p17_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_adv320B1Span3p17_6_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_13_valid : leaf_adv320B1Span3p17_6_13.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p17_6_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_14_valid : leaf_adv320B1Span3p17_6_14.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p17_6_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_15_valid : leaf_adv320B1Span3p17_6_15.Valid model_adv320B1Span3p17_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p17_6_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_16_valid : leaf_adv320B1Span3p17_6_16.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p17_6_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_6_17_valid : leaf_adv320B1Span3p17_6_17.Valid model_adv320B1Span3p17_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p17_6_17 (by decide +kernel)

private theorem valid_adv320B1Span3p17_6 : tree_adv320B1Span3p17_6.Valid model_adv320B1Span3p17_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p17_6_0_valid,⟨⟨leaf_adv320B1Span3p17_6_1_valid,leaf_adv320B1Span3p17_6_2_valid⟩,⟨leaf_adv320B1Span3p17_6_3_valid,leaf_adv320B1Span3p17_6_4_valid⟩⟩⟩,⟨leaf_adv320B1Span3p17_6_5_valid,leaf_adv320B1Span3p17_6_6_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p17_6_7_valid,leaf_adv320B1Span3p17_6_8_valid⟩,leaf_adv320B1Span3p17_6_9_valid⟩,⟨leaf_adv320B1Span3p17_6_10_valid,leaf_adv320B1Span3p17_6_11_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p17_6_12_valid,⟨leaf_adv320B1Span3p17_6_13_valid,leaf_adv320B1Span3p17_6_14_valid⟩⟩,⟨leaf_adv320B1Span3p17_6_15_valid,⟨leaf_adv320B1Span3p17_6_16_valid,leaf_adv320B1Span3p17_6_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p17_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_6.orders model_adv320B1Span3p17_6.signs := by
    simpa only [model_adv320B1Span3p17_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_6.orders model_adv320B1Span3p17_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_6.orders model_adv320B1Span3p17_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p17_0_0_valid
    · exact cap_adv320B1Span3p17_0_2_valid
    · exact cap_adv320B1Span3p17_0_9_valid
    · exact cap_adv320B1Span3p17_0_10_valid
    · exact cap_adv320B1Span3p17_0_1_valid
    · exact cap_adv320B1Span3p17_3_1_valid
    · exact cap_adv320B1Span3p17_2_6_valid
    · exact cap_adv320B1Span3p17_0_11_valid
    · exact cap_adv320B1Span3p17_2_3_valid
  have hExtra : model_adv320B1Span3p17_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_6.extra.bound := by
    simp only [model_adv320B1Span3p17_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_6.signs i (model_adv320B1Span3p17_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_6 valid_adv320B1Span3p17_6
private def model_adv320B1Span3p17_7 : ChartReplay 128 35 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 482955662226805911877751358942579159759993978295725015682864041712139773984739654635478580667816052019806258730032039858751908393604286749174889871633982714450974656951391601218477906702937621897608586201243082110853959595415468172929238203269026295593781575471506960465359683280390493499602063043193877787883062215642720879856950358872448965421048563042284131472664875973583263467930653653538117678906756229995551481534373996795897256550344702713997112481673014834931190714826311573288686231209773596523390086839237360002430157053203389820328353948742004023206763958508553624214794765016434768607051019227969078191866441930786026555265839209238337675067493912227654424125627279574733804198374958321317313324753916137794665174077552425813591356473055024653831450693531195629982297790281377334267841331171673746069278055498204364627206437645255736376912929196908002369976215739462866686891069298402287623769 j.val
  caps := ![cap_adv320B1Span3p17_0_0,cap_adv320B1Span3p17_0_2,cap_adv320B1Span3p17_0_1,cap_adv320B1Span3p17_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span3p17_7_0 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 1127296422167238758526573031727092039826149397878350429978695910156860735043688790636613674083252888880397403893298581049563187193817454573652664011065027718876951040941069284320920539426086095453631722449295668595478600071903337864815871900483840 (-2015640618479792150961/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_1 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 463348263930172988492639637886433394126161504464299899995329182922102042943399630166388844912887467302927868029338467969828114068637304984620829955960741868484138332568695040615825864167753772301603825469179998962880161399433117306437492743102721 (-2033011319931374112219/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_2 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 438921790293583149473971560318188962317014726632355365334823110761568266509404895660579521567275031697891084812097010694882523651477991427270136403112469527473223426912025736643735971426260331709329032381801764523620682680091468389106301475569920 (-510611283972881298537/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_3 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 354253452826316276306746784649418569251974479610709587376894054949274937307862205959552539423698905361414904043189626942246916122218807484431940790544543780006971601520548610879948022818842939252053431159185968118564082001181332767090144992002305 (-203766949033891767663/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_4 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 2895348058792593579541637168263863470240002927455142866589363872223282006682597310494428213331854905483878765936938849830227864329095642627470838380860993525556470236610776496295467515799708843644127293557110914623248412316758232264938023660449922 (-1983482503244351547/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_5 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 3391911342851037944064084860101124572385073882038472573967570831689089253809389527802222230525880759760149349920895491018718972030135907374244808155880126359605246951800298438600220806965273611730140496663105617506622338062815612293220844921847938 (-1953346067189116521/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p17_7_6 : ReplayLeaf 35 4 := (decodeReplayLeaf 16 3540495698242292049384841201932782262560018928167631779287734477301765076353931380032153678857018007604390687114670529162665802482459612366222567491206763512390735847585500612063349829600628200928858840904434832770937966745936028837115485516853378 (-407782677432337137/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p17_7 : ChartTree 35 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_7_0)
          (.leaf leaf_adv320B1Span3p17_7_1))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p17_7_2)
          (.leaf leaf_adv320B1Span3p17_7_3)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p17_7_4)
        (.leaf leaf_adv320B1Span3p17_7_5)))
    (.leaf leaf_adv320B1Span3p17_7_6)

private theorem support_adv320B1Span3p17_7 : ∀ j, ((model_adv320B1Span3p17_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p17_7_0_valid : leaf_adv320B1Span3p17_7_0.Valid model_adv320B1Span3p17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p17_7_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_1_valid : leaf_adv320B1Span3p17_7_1.Valid model_adv320B1Span3p17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p17_7_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_2_valid : leaf_adv320B1Span3p17_7_2.Valid model_adv320B1Span3p17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p17_7_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_3_valid : leaf_adv320B1Span3p17_7_3.Valid model_adv320B1Span3p17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p17_7_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_4_valid : leaf_adv320B1Span3p17_7_4.Valid model_adv320B1Span3p17_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p17_7_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_5_valid : leaf_adv320B1Span3p17_7_5.Valid model_adv320B1Span3p17_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv320B1Span3p17_7_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p17_7_6_valid : leaf_adv320B1Span3p17_7_6.Valid model_adv320B1Span3p17_7 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p17_7) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p17_7_6 (by decide +kernel)

private theorem valid_adv320B1Span3p17_7 : tree_adv320B1Span3p17_7.Valid model_adv320B1Span3p17_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p17_7_0_valid,leaf_adv320B1Span3p17_7_1_valid⟩,⟨leaf_adv320B1Span3p17_7_2_valid,leaf_adv320B1Span3p17_7_3_valid⟩⟩,⟨leaf_adv320B1Span3p17_7_4_valid,leaf_adv320B1Span3p17_7_5_valid⟩⟩,leaf_adv320B1Span3p17_7_6_valid⟩

theorem middlePrimal_replay_adv320B1Span3p17_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p17_7.orders model_adv320B1Span3p17_7.signs := by
    simpa only [model_adv320B1Span3p17_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p17_7.orders model_adv320B1Span3p17_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p17_7.orders model_adv320B1Span3p17_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p17_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p17_0_0_valid
    · exact cap_adv320B1Span3p17_0_2_valid
    · exact cap_adv320B1Span3p17_0_1_valid
    · exact cap_adv320B1Span3p17_0_11_valid
  have hExtra : model_adv320B1Span3p17_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p17_7.extra.bound := by
    simp only [model_adv320B1Span3p17_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p17_7.signs i (model_adv320B1Span3p17_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p17_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p17_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p17_7 valid_adv320B1Span3p17_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p17_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p17_7 p ha hb X h

#print axioms solution
