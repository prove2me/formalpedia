-- Prove2me | solution 1 for Hlawka320.advB1Span9p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T19:18:12.166527+00:00
-- url     : https://prove2.me/submissions/65cad342-9199-4914-a0ec-3ddc9a06f69f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span9N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower320B1Span9N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span9N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span9N128 : supportGridAdverse375BLower320B1Span9N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_adv320B1Span9p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_0_valid : cap_adv320B1Span9p36_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_1_valid : cap_adv320B1Span9p36_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_2_valid : cap_adv320B1Span9p36_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_3_valid : cap_adv320B1Span9p36_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_4_valid : cap_adv320B1Span9p36_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_5_valid : cap_adv320B1Span9p36_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_6_valid : cap_adv320B1Span9p36_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_7_valid : cap_adv320B1Span9p36_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_8_valid : cap_adv320B1Span9p36_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_9_valid : cap_adv320B1Span9p36_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_10_valid : cap_adv320B1Span9p36_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_11_valid : cap_adv320B1Span9p36_0_11.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_11) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p36_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p36_0_12_valid : cap_adv320B1Span9p36_0_12.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p36_0_12) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p36_0 : ChartReplay 128 88 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 8396353909414739227829243094926871858809223414250482754606488003939585627040700057180901420671784753909325346047876969905735574217493280507397263343022946703874230330712950823659806027863799645214072153255414427751785719885186491910198101977472913424418417061161727553494207355615459519650405927091278224382575927768364973647698362662007063556313919518715132598199799398199671744186424569804551294177627831620462709989888074628004679946552053942485552707013930584066787182184720058649036224107243941322687461926474858090646659061919724765903838663649318013096261050686945428150315738849554759309591801724744037038952894974870770652179961686394241991797522346690504054586253588217248663101468644259275789953287271427501224032598869648501582824662200282158665631334850334010701978103721701374553408906810397651756150839842893104424253624594118224106463624491278604076939957393816980316364788208719455566633464659944323073774594739706211885168112814633600299501926136643328415846679107522303237477576144223321761403991704232731601074897615966806058505633936407440774394460709999086133061695682204227575723900683031250815989178920210845775545536584085323170970417473181357610930870926378770860773258284796107774796391564182499569368174058058941548703984643667980131806704825559631106891824579662771910201876995449287256364862838764164261968972610613713632502253368681872015604222377194799541973995092785851568331880052402805339203664276272779126570221642133417480920745851270369232294757797909826729616728330843980324002256276813922195736358962098998388013660977388262948082610881888731669489252419091127399854053454655301254650256607434651625639400705063580630626973636422368155769191462368074004702603328511630248391034941484552594041819524187137544637821757864690623108409434753869056495763192324552012804578533519092557355502740938302019347309173863684390279976207030617637531477672947659841792459240740362995312905341481150840239284738507105531638566872355506956839106736914512144471652687669075673365261123213942502745165042305279199652061716980046483388482683532531392256081886386520039290394060567313067596021425097753705246136408874392328980809209022897904276494084571613873499091529161509261414030972944040882486128651244068298028734698044310773903891817806428690486698836 j.val
  caps := ![cap_adv320B1Span9p36_0_0,cap_adv320B1Span9p36_0_1,cap_adv320B1Span9p36_0_2,cap_adv320B1Span9p36_0_3,cap_adv320B1Span9p36_0_4,cap_adv320B1Span9p36_0_5,cap_adv320B1Span9p36_0_6,cap_adv320B1Span9p36_0_7,cap_adv320B1Span9p36_0_8,cap_adv320B1Span9p36_0_9,cap_adv320B1Span9p36_0_10,cap_adv320B1Span9p36_0_11,cap_adv320B1Span9p36_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span9p36_0_0 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3592998211305562257347860038868216021845037917257879047384643678539456839430227641665614054454050720938391722525654996142763332398945550428390130680289186219810581363746267944433998575597767267634471776184095119464289907349606672703640387732599040 (-3523760261797972066493187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_1 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3509074946310375543468830461228744164399201828321689804791282759704381417538275630070165251755434967525498496882563584702682742730687061743348900657312088721229730561056537202054589841660257691649736502501702990792494000031575270915680427197542530 (-68829084895223244933/17030000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_2 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3579500144479697497108707306387572604812240632042124578077259963215570377155447025883689684756766362413323258534734117139197379863982762369669352637978519327324949833972392311118699841608268532009662159618944859114499669360452574030529244504486144 (-877630591294977767207553/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_3 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3581326216697844980810512706234368991683181392501706784071587794224639487498945959996095198466551591922909620021048622183195932554765069720229331567104451969559341888297384719735204681184351309481088011456754539302268486966288180923567853403664512 (-878078312446555195345053/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_4 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3574317847012643492074158221344634951887656034067531539589883567754500283533695296833152290568610269314792325942874564368150777773636258252583643662797841627080170076893025672386307926687269028799723725488382105933040107995825733621984136842023040 (-140217596714365002605481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_5 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3490520701259190888387158845269102152623695570133800768560927151174054957248491699786684428450811665043567819197903218299951533140050675377289328645969676756169368545345836063486447986256101137175405845009126623600880379145361923454663787807469829 (-684651510294481095120231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_6 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3567374672796681501299109383232723021176657974770690330294539719717902347678685257585921711387408632585519838855790357183755003740293755178058759438509942789539810203967744191118650688046396166134400798972771062317087159892297945317001504971276418 (-699726100161934793520231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_7 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3344755353157162155533281735086878813057252295579952747058356312592207506545721269433860021386664449829494582812353583349424649244866600622880055695610415679548904284286930154721613947935667305654264402251100349191920071347878775000058795310178434 (-3280301149837052388479733/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_8 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3474083472649651965398374787200231271395947576212010634123366314265564779105313268508399655415728092066787650087266213895883354902689336972681814600664415552792660910394907142988912087116303547520131902346362146283752548933204161561483916647243906 (-3407137084868680435861257/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_9 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3589858488150274065591202805909431663629454591837791750114970046024031731131528160846647861789099869657751113535283372284188119984515125382542758933635981671387339825052087648215024041585401420969126792851833059002326439023973674799800841618280578 (-352068108444332361201807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_10 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3578798257819842154122695321637536175631519581588179545857851482853679278625319373591197265877551355219985591266632571864124488753623689727454830739299011524203109315118926132313941748717202078808021513763857624539765670305160158321658629628588292 (-3509833956657711908453013/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_11 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3524738060119347541114012118484951564184188098545037969906376309172207093075857563293170811404031389114158734877167586752087180191761784910881289360319911962204442492288752947521678683854921272819550874794913487445939023003966458231114211528159362 (-3522967173154269510593187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_12 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 2867780351278695605523177256536627080489544737191436663180944806782988366540229825206101689873920546550950321518505424879521703592265863439763208794233499905855226067418507299373851399778773045152167811508647343840071438721148173515873364091052162 (-85456934076836407532637/21287500000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_13 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3126170468765780964903873503371000163215275645191554923537285987556436956891483663740214063033821129819465855136078730821467705172922514225964040164480451189605866400304901478980851795559995782768463729533178973622357167948009303910038283805110402 (-86853166022342383750137/21287500000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_14 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3544336057804728453257773314856976848222404242368582634172286578841279296220147772961035265845690736459278140681681793051840383057391357334547653007016648632189553445438457110457724670799293834081358679164882303253096432373336707655964048469254410 (-3476035901794258436944221/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_15 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3565866190812831262082129556081240683173645612157447600127848095864932358861075226263278249615908070817962040655264857064772003008622254607219583209919919249490416460460397018558407055350100858437957492338381474423146616541225078754370952334508162 (-3497151118140268371075039/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_16 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3562834901032871270165577526298691668614353678057319751489102486013607731200954581384224727348929643918890116217875399016445593759513455730038852274232512337282618416401067351079535213135844933144136392881249027686679763102159033025648158572757259 (-3494178234983353961452623/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_0_17 : ReplayLeaf 88 13 := (decodeReplayLeaf 16 3464891041721436566982378687036684762752923650968298298662820010489621477181136411674895442475180128124216285328783275415359683442366283769443226520932357297614742567598330792626299690547799849531663863952999141810806951772522486036007446276436235 (-3398121741596175823274883/851500000000000000000000:ℚ) true)

private def tree_adv320B1Span9p36_0 : ChartTree 88 13 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.split 2 false
                        (.leaf leaf_adv320B1Span9p36_0_0)
                        (.leaf leaf_adv320B1Span9p36_0_1))
                      (.leaf leaf_adv320B1Span9p36_0_2))
                    (.split 1 false
                      (.leaf leaf_adv320B1Span9p36_0_3)
                      (.leaf leaf_adv320B1Span9p36_0_4)))
                  (.leaf leaf_adv320B1Span9p36_0_5))
                (.leaf leaf_adv320B1Span9p36_0_6))
              (.leaf leaf_adv320B1Span9p36_0_7))
            (.leaf leaf_adv320B1Span9p36_0_8))
          (.leaf leaf_adv320B1Span9p36_0_9))
        (.split 0 false
          (.leaf leaf_adv320B1Span9p36_0_10)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span9p36_0_11)
              (.leaf leaf_adv320B1Span9p36_0_12))
            (.leaf leaf_adv320B1Span9p36_0_13))))
      (.leaf leaf_adv320B1Span9p36_0_14))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span9p36_0_15)
        (.leaf leaf_adv320B1Span9p36_0_16))
      (.leaf leaf_adv320B1Span9p36_0_17))

private theorem support_adv320B1Span9p36_0 : ∀ j, ((model_adv320B1Span9p36_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p36_0_0_valid : leaf_adv320B1Span9p36_0_0.Valid model_adv320B1Span9p36_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span9p36_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_1_valid : leaf_adv320B1Span9p36_0_1.Valid model_adv320B1Span9p36_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span9p36_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_2_valid : leaf_adv320B1Span9p36_0_2.Valid model_adv320B1Span9p36_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p36_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_3_valid : leaf_adv320B1Span9p36_0_3.Valid model_adv320B1Span9p36_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span9p36_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_4_valid : leaf_adv320B1Span9p36_0_4.Valid model_adv320B1Span9p36_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span9p36_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_5_valid : leaf_adv320B1Span9p36_0_5.Valid model_adv320B1Span9p36_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span9p36_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_6_valid : leaf_adv320B1Span9p36_0_6.Valid model_adv320B1Span9p36_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span9p36_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_7_valid : leaf_adv320B1Span9p36_0_7.Valid model_adv320B1Span9p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p36_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_8_valid : leaf_adv320B1Span9p36_0_8.Valid model_adv320B1Span9p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p36_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_9_valid : leaf_adv320B1Span9p36_0_9.Valid model_adv320B1Span9p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span9p36_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_10_valid : leaf_adv320B1Span9p36_0_10.Valid model_adv320B1Span9p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span9p36_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_11_valid : leaf_adv320B1Span9p36_0_11.Valid model_adv320B1Span9p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span9p36_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_12_valid : leaf_adv320B1Span9p36_0_12.Valid model_adv320B1Span9p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p36_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_13_valid : leaf_adv320B1Span9p36_0_13.Valid model_adv320B1Span9p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span9p36_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_14_valid : leaf_adv320B1Span9p36_0_14.Valid model_adv320B1Span9p36_0 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span9p36_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_15_valid : leaf_adv320B1Span9p36_0_15.Valid model_adv320B1Span9p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span9p36_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_16_valid : leaf_adv320B1Span9p36_0_16.Valid model_adv320B1Span9p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p36_0_16 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_0_17_valid : leaf_adv320B1Span9p36_0_17.Valid model_adv320B1Span9p36_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span9p36_0_17 (by decide +kernel)

private theorem valid_adv320B1Span9p36_0 : tree_adv320B1Span9p36_0.Valid model_adv320B1Span9p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p36_0_0_valid,leaf_adv320B1Span9p36_0_1_valid⟩,leaf_adv320B1Span9p36_0_2_valid⟩,⟨leaf_adv320B1Span9p36_0_3_valid,leaf_adv320B1Span9p36_0_4_valid⟩⟩,leaf_adv320B1Span9p36_0_5_valid⟩,leaf_adv320B1Span9p36_0_6_valid⟩,leaf_adv320B1Span9p36_0_7_valid⟩,leaf_adv320B1Span9p36_0_8_valid⟩,leaf_adv320B1Span9p36_0_9_valid⟩,⟨leaf_adv320B1Span9p36_0_10_valid,⟨⟨leaf_adv320B1Span9p36_0_11_valid,leaf_adv320B1Span9p36_0_12_valid⟩,leaf_adv320B1Span9p36_0_13_valid⟩⟩⟩,leaf_adv320B1Span9p36_0_14_valid⟩,⟨⟨leaf_adv320B1Span9p36_0_15_valid,leaf_adv320B1Span9p36_0_16_valid⟩,leaf_adv320B1Span9p36_0_17_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span9p36_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p36_0.orders model_adv320B1Span9p36_0.signs := by
    simpa only [model_adv320B1Span9p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p36_0.orders model_adv320B1Span9p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p36_0.orders model_adv320B1Span9p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p36_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p36_0_0_valid
    · exact cap_adv320B1Span9p36_0_1_valid
    · exact cap_adv320B1Span9p36_0_2_valid
    · exact cap_adv320B1Span9p36_0_3_valid
    · exact cap_adv320B1Span9p36_0_4_valid
    · exact cap_adv320B1Span9p36_0_5_valid
    · exact cap_adv320B1Span9p36_0_6_valid
    · exact cap_adv320B1Span9p36_0_7_valid
    · exact cap_adv320B1Span9p36_0_8_valid
    · exact cap_adv320B1Span9p36_0_9_valid
    · exact cap_adv320B1Span9p36_0_10_valid
    · exact cap_adv320B1Span9p36_0_11_valid
    · exact cap_adv320B1Span9p36_0_12_valid
  have hExtra : model_adv320B1Span9p36_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p36_0.extra.bound := by
    simp only [model_adv320B1Span9p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p36_0.signs i (model_adv320B1Span9p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p36_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p36_0 valid_adv320B1Span9p36_0
private def model_adv320B1Span9p36_1 : ChartReplay 128 79 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 81887483015343149936144367249976731737276009895738902299450798895768724825627951756750424385811411807735770663691571676746980418687763102452361159229986726138839621565996897867367280087819811102144531419153525998131227468582318772165047247092183144413847212319625080024834390817751901028583881792346019258961832161078511579439159959618776125850467438363665237734837462431068216111332317057933894313943812614094307198199696818816402066036590167699197156399892979343959213008307380172483161261421353383576518846091302264409652395762495554295006975067254257530590979171872459424215194510888573478232403732377872403571556063164715530547022386753887719691056080465255587392214847303617753342963644800523439162029662566822421894433839590899289770313946206188580042220241203928817439087333340014289976107663355850690626112272357058881515617564762448096739777890640998075773099171927899225832047140322633758950873233852882790101058193258562651479640291630199512354458392957157453237040296505038265615127327485431334871727863798033625084426246249943482908714475208145916914381342933768782509538856369478269356530778342190619740946727955260699090304200833927350354801274824019857360074726701743980161499285802245673546483187883295143845632358605867612708168782184420577738787874665402836031433132922223950634532715299344299563307954731092514907335890556025918105262200996654039307984670257963944680676589161921693145734165871815272510374628448137453025911223815237280638333666656539006793015998089186233022316334794771585296306576358401388141920379711004314543365570324772579130444889174731044012973594979897216496541165401859362022570692312249735815401127630201485231300463757016166791460223076520792916398058287543264276014102004680931707900160454671965940293805718714020852839298800506619039565463371887445713398434908272301009576144716149301142093049327324960517564520684710525373722329951537868289094103964712262954574236671418462327738561795062698535851227221736123244909917392075675507480317108972373994129104091748370205213655128138891320331823792 j.val
  caps := ![cap_adv320B1Span9p36_0_0,cap_adv320B1Span9p36_0_4,cap_adv320B1Span9p36_0_3,cap_adv320B1Span9p36_0_5,cap_adv320B1Span9p36_0_6,cap_adv320B1Span9p36_0_7,cap_adv320B1Span9p36_0_8,cap_adv320B1Span9p36_0_9,cap_adv320B1Span9p36_0_10,cap_adv320B1Span9p36_0_11]
  extra := asRow 0 0

private def leaf_adv320B1Span9p36_1_0 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3592815309753422966394537176459534932920588077078132643502055830708821460425235788374660167596483015545729691199725094147939101298932364213051308959910945109087952104505440934862869750348356912907179719864442868661155012306816451663888899977736448 (-3523581006473671244243187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_1 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3577970356105978774451665701602926423641975217618627187510601498456230317056298214038825115108945133962116884224417287855983043369777092665024720413053825250830209022068179846362575725696949631821298531238706720786160329197138461003052261397197056 (-140360883105824095097481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_2 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3592621025692270864437572527220025037930468201980367105963131628594403997740824167072124380575070433077261088841424385361303944466672922850497529872167841215528615857194628705965942266395911599834132198190820541170155905200390058730918622087573632 (-140935616327702236553481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_3 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3490595534093041292863989629532267504782744827972518402592024869401176564324822127021011070083837597972667893442752293536909071728692206685547939087413222899785620561033066311358342396286831870116895667793276424054360632067605290473869423342743811 (-3423330963782576965793187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_4 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3566919971515608752230702050456146762441003522870820948459397644267313133696212819740984248193528231572724426003437209457423383682889627125785200670658802639078125578321096609949567672698107300770327926896425757579862916328393456199752429397037186 (-699636923387055026010231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_5 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 2889102733962122696223479396718678572348952100842533009881323880632471355730082576902724208421332256815630198519679562152306299541341712749652790272922225079640777741070037864270704248861309035649982594487862080230622798568804875675693571887558913 (-1416714533758573465782057/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_6 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3226283959320244458778799677828820071063390690511490632099530673358849054824416643799822618511910250615824398522623740422147996042470382902323803819576769981164595141843162863087901994364841814293187061400737565741341024746146079030522656219427073 (-3164112681522703726875117/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_7 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3558995974051660107422777591074997178008971969605526137136512072516956924451794432873336840281879671325382541259425285713884471840365259576050134307184617759813207514411658197399279626057632331877500060238474999355015289438216399279984179080294657 (-3490413251213651255175273/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_8 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3563988727999072939656691046559180780427044414978382754794517372195181424457848833708354430980128046075573900443873590818965340404986263229341067762961705432036158490603669671100991909499708190700745356032034361198117602430009902673693604752093447 (-139812392061406917490437/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_9 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3495123037752172549384763054602946693624124220907424657377666282469260594483960204989728739740462176765794450179148203411785374557974633439247074815271977711839526001723828450675113421882376842954546184197365404833349144641414375526840219344793863 (-881010261826256459968407/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_10 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3572615497718542627427849551720468243721841782809650138663056838319771408867896651205570105191738879310553902600815900791126677964418376682294837720066857768264663475687021739800341702011604322262504474374707385105838722516760357461059218587017480 (-3503770334671834425288729/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_11 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3555729428387490524042425910659145858030246400525147073361622813876533268341414402987207610614198311306750439784421307729820589349976865005701795584395055116671763488081870782075417797207303418896563421315876447104870244265293518649120830612586626 (-348720972098841288651807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_12 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3575331906145068314938472453128838650555496614811556180902117586084354747356641712543089745096366793770460422359686338102026247950417948168090075667823050850855510152362644651274974732478688884295870888190119075062451699951301049183541537754804489 (-70128689220196844721/17030000000000000000:ℚ) true)
private def leaf_adv320B1Span9p36_1_13 : ReplayLeaf 79 10 := (decodeReplayLeaf 16 3461454696111610691011743375608704134004386769786962596664825029480266042166919945646404356964864102636875352306288474834743196621357122086270564910587364237046353838118904557995494079958882761936382856722848695443543371957611964303365677580513545 (-1697375825550772398933957/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p36_1 : ChartTree 79 10 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv320B1Span9p36_1_0)
                      (.leaf leaf_adv320B1Span9p36_1_1))
                    (.leaf leaf_adv320B1Span9p36_1_2))
                  (.leaf leaf_adv320B1Span9p36_1_3))
                (.leaf leaf_adv320B1Span9p36_1_4))
              (.leaf leaf_adv320B1Span9p36_1_5))
            (.leaf leaf_adv320B1Span9p36_1_6))
          (.leaf leaf_adv320B1Span9p36_1_7))
        (.split 1 false
          (.leaf leaf_adv320B1Span9p36_1_8)
          (.leaf leaf_adv320B1Span9p36_1_9)))
      (.leaf leaf_adv320B1Span9p36_1_10))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span9p36_1_11)
        (.leaf leaf_adv320B1Span9p36_1_12))
      (.leaf leaf_adv320B1Span9p36_1_13))

private theorem support_adv320B1Span9p36_1 : ∀ j, ((model_adv320B1Span9p36_1.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p36_1_0_valid : leaf_adv320B1Span9p36_1_0.Valid model_adv320B1Span9p36_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span9p36_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_1_valid : leaf_adv320B1Span9p36_1_1.Valid model_adv320B1Span9p36_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p36_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_2_valid : leaf_adv320B1Span9p36_1_2.Valid model_adv320B1Span9p36_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span9p36_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_3_valid : leaf_adv320B1Span9p36_1_3.Valid model_adv320B1Span9p36_1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span9p36_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_4_valid : leaf_adv320B1Span9p36_1_4.Valid model_adv320B1Span9p36_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span9p36_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_5_valid : leaf_adv320B1Span9p36_1_5.Valid model_adv320B1Span9p36_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p36_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_6_valid : leaf_adv320B1Span9p36_1_6.Valid model_adv320B1Span9p36_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span9p36_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_7_valid : leaf_adv320B1Span9p36_1_7.Valid model_adv320B1Span9p36_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p36_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_8_valid : leaf_adv320B1Span9p36_1_8.Valid model_adv320B1Span9p36_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span9p36_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_9_valid : leaf_adv320B1Span9p36_1_9.Valid model_adv320B1Span9p36_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span9p36_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_10_valid : leaf_adv320B1Span9p36_1_10.Valid model_adv320B1Span9p36_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span9p36_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_11_valid : leaf_adv320B1Span9p36_1_11.Valid model_adv320B1Span9p36_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span9p36_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_12_valid : leaf_adv320B1Span9p36_1_12.Valid model_adv320B1Span9p36_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p36_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p36_1_13_valid : leaf_adv320B1Span9p36_1_13.Valid model_adv320B1Span9p36_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p36_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span9p36_1_13 (by decide +kernel)

private theorem valid_adv320B1Span9p36_1 : tree_adv320B1Span9p36_1.Valid model_adv320B1Span9p36_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p36_1_0_valid,leaf_adv320B1Span9p36_1_1_valid⟩,leaf_adv320B1Span9p36_1_2_valid⟩,leaf_adv320B1Span9p36_1_3_valid⟩,leaf_adv320B1Span9p36_1_4_valid⟩,leaf_adv320B1Span9p36_1_5_valid⟩,leaf_adv320B1Span9p36_1_6_valid⟩,leaf_adv320B1Span9p36_1_7_valid⟩,⟨leaf_adv320B1Span9p36_1_8_valid,leaf_adv320B1Span9p36_1_9_valid⟩⟩,leaf_adv320B1Span9p36_1_10_valid⟩,⟨⟨leaf_adv320B1Span9p36_1_11_valid,leaf_adv320B1Span9p36_1_12_valid⟩,leaf_adv320B1Span9p36_1_13_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span9p36_1 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p36_1.orders model_adv320B1Span9p36_1.signs := by
    simpa only [model_adv320B1Span9p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p36_1.orders model_adv320B1Span9p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p36_1.orders model_adv320B1Span9p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p36_1.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p36_0_0_valid
    · exact cap_adv320B1Span9p36_0_4_valid
    · exact cap_adv320B1Span9p36_0_3_valid
    · exact cap_adv320B1Span9p36_0_5_valid
    · exact cap_adv320B1Span9p36_0_6_valid
    · exact cap_adv320B1Span9p36_0_7_valid
    · exact cap_adv320B1Span9p36_0_8_valid
    · exact cap_adv320B1Span9p36_0_9_valid
    · exact cap_adv320B1Span9p36_0_10_valid
    · exact cap_adv320B1Span9p36_0_11_valid
  have hExtra : model_adv320B1Span9p36_1.extra.eval (chartPoint p X)≤model_adv320B1Span9p36_1.extra.bound := by
    simp only [model_adv320B1Span9p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p36_1.signs i (model_adv320B1Span9p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p36_1 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p36_1 valid_adv320B1Span9p36_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p36_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span9p36_1 p ha hb X h

#print axioms solution
