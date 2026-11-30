-- Prove2me | solution 1 for Hlawka320.advB1Span9p39
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T19:07:34.832144+00:00
-- url     : https://prove2.me/submissions/eaa50c06-b534-4434-bcf8-49f0450dd343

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
private def cap_adv320B1Span9p39_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_0_valid : cap_adv320B1Span9p39_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_1_valid : cap_adv320B1Span9p39_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_2_valid : cap_adv320B1Span9p39_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_3_valid : cap_adv320B1Span9p39_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_4_valid : cap_adv320B1Span9p39_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_5_valid : cap_adv320B1Span9p39_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_6_valid : cap_adv320B1Span9p39_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_7_valid : cap_adv320B1Span9p39_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_8_valid : cap_adv320B1Span9p39_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_9_valid : cap_adv320B1Span9p39_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3336748673337/5000000000000:ℚ),(39167527/100000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_0_10_valid : cap_adv320B1Span9p39_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p39_0 : ChartReplay 128 88 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 6428530002178514930470124807802044278892026730690700121230751686195166401172545485628654801115939945814746194582762898204277705317986458829006847008366700094735300873376239838276632941512713937993484183596042189994287229001561810595010015518055892098011830621930026356862998798410942720915238086024765250241635090346736790004693361769720423968244558149916923916289041822718859181119453812437977234402424654189935638135285564694400241145790190073477621623772529084572987251646216882892935538408109201375744008752976305708249025895391736229228804106805240516139637868178207936066019749527584338400833002286909049108918180614207219583679630778004850764139116556260405563684874508822353750415068591374894430059663481684995687276937056173913858580364271201857552240937477094110869652978844478520523618501810242258127327641913069400824324159261072572757966523523752002102715137879511705117987998847527216592083919316238820253826495479010696507944023859532968746641101084486259708782111301594505832369033974841218173519572943705991647978096432529640867164373842223174403481392676705215293232364020710262223332369819636934949773695744876224279171411169631178946680108421379542671531525887489580700414527270097009019945949246174244309051911063048365199487513928477260838193377551191475009228142170050742583893667564940640950365863108833448581733904764340701648993537584966623262745649661517395710777731020763655414686454429825251201000018139867918892546392051336480157665554177699437794216897389173274510911694400099069498343851200878458364573990412281960361489174550833681934932553447246244617570590109913865744733281640988630012034430859425912212460742055864106561370226909274993618215479357687114060512145010115783202353103802127569142600853344320737319276491058323826951019806921397617277398887229866283137251852408038385125510638541417078401201631913781874967396861656022856796362852942255029629299904431386670226142286941220640297746534141794439417924509356748823005930890097076110192768737519558675269613908014858644984721470388361771933339347143857227390025332319311222115388526235530204040983923322734130333916325594523144307476290822834585220019865126247806347862123570220904520970835504151220320539180525638051545109413397688944506090060360701990325262875866506795488654807724 j.val
  caps := ![cap_adv320B1Span9p39_0_0,cap_adv320B1Span9p39_0_1,cap_adv320B1Span9p39_0_2,cap_adv320B1Span9p39_0_3,cap_adv320B1Span9p39_0_4,cap_adv320B1Span9p39_0_5,cap_adv320B1Span9p39_0_6,cap_adv320B1Span9p39_0_7,cap_adv320B1Span9p39_0_8,cap_adv320B1Span9p39_0_9,cap_adv320B1Span9p39_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span9p39_0_0 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3593087369951670381087302583409266243319348793721080935964206116607050632207603830744438359560496004745300519399998137485421040345103106282022134114022766206690277766248082523644699879406732190044454814713190409996400379174788564957414033955291266 (-3523847753908114445679561/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_1 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3578989025545258319121999250737844896014740116751507597226683256989584368696742960150544033301407259515372764318213418293319561784933008057389196950709112056890355503942502042357668447270140309104621802459818394559199417336996882690911738153021568 (-140400842810303596943481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_2 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3592203623616931180113425575273852648846359613811577960617272631336042109998866050532000421509556892896972259315551635010926482636612114904559987580926498362481342454552007955099878413510441794719442208414910507966607128601100991150808015201091714 (-1761490521428459343671919/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_3 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3497372450746014631248485938597111755407034540560012541946231098438777911855818208948657436305831708145319685479131693278697538975738083941888414595124240480143527168561583403809046330822409786191141620606677886486339007024721716503703282543779970 (-214373582336360932866123/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_4 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3567647410215145701523586022727731660638441116913417318743612893262320029862953708850321366107841793550639594017131297395644850255178633681024393512010517123896921219602791599034057755283053629418298445122314298486313095940892413790928829518332034 (-699779604350442448080231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_5 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3271162639756771639997646911628490944748483973025291328236443958425689823646044950003823149867808636770592247622195787970827071253407207058922760413800571728700203296459578585116880955485887808656828969598079237080562614427288361511880921787859074 (-3208126596112656135293187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_6 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2967450939812000168935067004759578965099446963426659495352162101119648105688622178395089075671671108172859442677210040395319624721660194495700166124332908047127431487410041846762455749404895025402166273816718426089869136565251118590834818568667266 (-2910267454469080456261491/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_7 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3586095618208687987445548702052169103684515158802542459439652097159847856319901810350248242107517383709418002298814748897024532290528736541752830568326265899339411398942895867051805372939446027038273978027778953766855320748755943671070223774740741 (-351699076827256191109581/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_8 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3569969989039229703192438131881632152481770703203577383823742525474771041855801644010531204495460926211622390636905386282556012666345286276124374414750431072694392790962782934840493064677594103620727776537831068246879731066276000545484493543928065 (-1750587915536299208006979/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_9 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3554327139742869386590189055276503860844600836712657521769106019910741812673590985699817955821368725712820173429580804028911636571989211479168516116320900326065156731692586088725411847749715340736455963954322943343226144557802767354357677960630402 (-880709618941336268405907/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_10 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3557806853493440409463343901679248454330595262737521511750680423265343014116694729364552433859786661198780952527537774740118946329421303097294171484977654296989333263388870927732138274893189126522730329697068398820792756220830398032769359375548546 (-1744623542868382651066491/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_11 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3575053777011809478091203265980506471538505600451617644736788909080710655889713029835027863568203936335408121576257545243467948654180742549342407824432563304640687285319999277217597440879164385556075461813586550710030465307892446737241697810722946 (-350616163476625245306807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_12 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3461436801869754561786120366506496171235363723001480975976679564407037861984506073936537141748898759360798542506485841407360853487402071974919674071556957198034175414014452991631872000486658372128544053207534887144361113376826688751244498719961349 (-67894682443874712117/17030000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_13 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 2419353828068250066985109270173175406076189461253317341853294101350164364574201560623840778392333681947791861493977637440821193270822296693497064102685461370400045141902025582124708106469198137739157968526376317820380860867956881301526668570751106 (-3484207116039361797620151/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_0_14 : ReplayLeaf 88 11 := (decodeReplayLeaf 16 3497377087099800196730649800876052063626069733663231213790874832982201746378056444452239867716172632079980732944081332788555317645154188912883174458378295452295733633468435620179931144988589919905409386513240227043216855994357996557191337966964866 (-1714990963857533736149883/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p39_0 : ChartTree 88 11 :=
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
                      (.leaf leaf_adv320B1Span9p39_0_0)
                      (.leaf leaf_adv320B1Span9p39_0_1))
                    (.leaf leaf_adv320B1Span9p39_0_2))
                  (.leaf leaf_adv320B1Span9p39_0_3))
                (.leaf leaf_adv320B1Span9p39_0_4))
              (.leaf leaf_adv320B1Span9p39_0_5))
            (.leaf leaf_adv320B1Span9p39_0_6))
          (.leaf leaf_adv320B1Span9p39_0_7))
        (.split 0 false
          (.leaf leaf_adv320B1Span9p39_0_8)
          (.leaf leaf_adv320B1Span9p39_0_9)))
      (.leaf leaf_adv320B1Span9p39_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B1Span9p39_0_11)
        (.split 1 false
          (.leaf leaf_adv320B1Span9p39_0_12)
          (.leaf leaf_adv320B1Span9p39_0_13)))
      (.leaf leaf_adv320B1Span9p39_0_14))

private def supportIndex_adv320B1Span9p39_0 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span9p39_0_through64 : ∀ j : Fin 64, ((model_adv320B1Span9p39_0.support (supportIndex_adv320B1Span9p39_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p39_0_through88 : ∀ j : Fin 24, ((model_adv320B1Span9p39_0.support (supportIndex_adv320B1Span9p39_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p39_0 : ∀ j, ((model_adv320B1Span9p39_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span9p39_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span9p39_0_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span9p39_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span9p39_0_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span9p39_0_0_valid : leaf_adv320B1Span9p39_0_0.Valid model_adv320B1Span9p39_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span9p39_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_1_valid : leaf_adv320B1Span9p39_0_1.Valid model_adv320B1Span9p39_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span9p39_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_2_valid : leaf_adv320B1Span9p39_0_2.Valid model_adv320B1Span9p39_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span9p39_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_3_valid : leaf_adv320B1Span9p39_0_3.Valid model_adv320B1Span9p39_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span9p39_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_4_valid : leaf_adv320B1Span9p39_0_4.Valid model_adv320B1Span9p39_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p39_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_5_valid : leaf_adv320B1Span9p39_0_5.Valid model_adv320B1Span9p39_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span9p39_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_6_valid : leaf_adv320B1Span9p39_0_6.Valid model_adv320B1Span9p39_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span9p39_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_7_valid : leaf_adv320B1Span9p39_0_7.Valid model_adv320B1Span9p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span9p39_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_8_valid : leaf_adv320B1Span9p39_0_8.Valid model_adv320B1Span9p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span9p39_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_9_valid : leaf_adv320B1Span9p39_0_9.Valid model_adv320B1Span9p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span9p39_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_10_valid : leaf_adv320B1Span9p39_0_10.Valid model_adv320B1Span9p39_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span9p39_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_11_valid : leaf_adv320B1Span9p39_0_11.Valid model_adv320B1Span9p39_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span9p39_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_12_valid : leaf_adv320B1Span9p39_0_12.Valid model_adv320B1Span9p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span9p39_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_13_valid : leaf_adv320B1Span9p39_0_13.Valid model_adv320B1Span9p39_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span9p39_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_0_14_valid : leaf_adv320B1Span9p39_0_14.Valid model_adv320B1Span9p39_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span9p39_0_14 (by decide +kernel)

private theorem valid_adv320B1Span9p39_0 : tree_adv320B1Span9p39_0.Valid model_adv320B1Span9p39_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p39_0_0_valid,leaf_adv320B1Span9p39_0_1_valid⟩,leaf_adv320B1Span9p39_0_2_valid⟩,leaf_adv320B1Span9p39_0_3_valid⟩,leaf_adv320B1Span9p39_0_4_valid⟩,leaf_adv320B1Span9p39_0_5_valid⟩,leaf_adv320B1Span9p39_0_6_valid⟩,leaf_adv320B1Span9p39_0_7_valid⟩,⟨leaf_adv320B1Span9p39_0_8_valid,leaf_adv320B1Span9p39_0_9_valid⟩⟩,leaf_adv320B1Span9p39_0_10_valid⟩,⟨⟨leaf_adv320B1Span9p39_0_11_valid,⟨leaf_adv320B1Span9p39_0_12_valid,leaf_adv320B1Span9p39_0_13_valid⟩⟩,leaf_adv320B1Span9p39_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span9p39_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p39_0.orders model_adv320B1Span9p39_0.signs := by
    simpa only [model_adv320B1Span9p39_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p39_0.orders model_adv320B1Span9p39_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p39_0.orders model_adv320B1Span9p39_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p39_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p39_0_0_valid
    · exact cap_adv320B1Span9p39_0_1_valid
    · exact cap_adv320B1Span9p39_0_2_valid
    · exact cap_adv320B1Span9p39_0_3_valid
    · exact cap_adv320B1Span9p39_0_4_valid
    · exact cap_adv320B1Span9p39_0_5_valid
    · exact cap_adv320B1Span9p39_0_6_valid
    · exact cap_adv320B1Span9p39_0_7_valid
    · exact cap_adv320B1Span9p39_0_8_valid
    · exact cap_adv320B1Span9p39_0_9_valid
    · exact cap_adv320B1Span9p39_0_10_valid
  have hExtra : model_adv320B1Span9p39_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p39_0.extra.bound := by
    simp only [model_adv320B1Span9p39_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p39_0.signs i (model_adv320B1Span9p39_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p39_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p39_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p39_0 valid_adv320B1Span9p39_0
private def cap_adv320B1Span9p39_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_0_valid : cap_adv320B1Span9p39_1_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_3_valid : cap_adv320B1Span9p39_1_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_3) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(609477/10000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_8_valid : cap_adv320B1Span9p39_1_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_14_valid : cap_adv320B1Span9p39_1_14.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_14) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(39167527/100000000:ℚ),(14235457/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_15_valid : cap_adv320B1Span9p39_1_15.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_15) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(1396433/4000000:ℚ),(49864141/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_16_valid : cap_adv320B1Span9p39_1_16.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_16) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_17 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(14235457/50000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_17_valid : cap_adv320B1Span9p39_1_17.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_17) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p39_1_18 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(49864141/100000000:ℚ),(1396433/4000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p39_1_18_valid : cap_adv320B1Span9p39_1_18.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p39_1_18) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p39_1 : ChartReplay 128 158 19 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 14524095992590723131209155748122186786863325498862766866631100296186989440485371819579442765561813496162632263345542427691545565492815622898418284209668127123883312617803294592728941773532635524862910753737080657357587674767518493853769581930793404576664392969791316592123050871662693572644764774846310416812850973105092225117261189735289228456030426676058478382006345977310687525143970915331603326993827310783019703725154394543592561674550246781840104488893844470270725797788412846621724339152330017184439957762759717400402150165812687150395096955226458425048671083930410574131384826903717551919120937286540209266050107273619682971660771083492692591687419947049348408870636230094831121846431681256597517073307211440912800101523649733765925018893456027498469036230009125009138433403125586437986186404070251073623036525052478573865322494088822581375674430270391063523625529033458611292563393350082671510701182564195738846484201870009633876818493536108275372606530278374120773426740502908992013420193338133963979798206438252553640317177602305826007198974548357681818949094502418463717785513168788999368231487049356391908743216423541620411115663555124907260680788516934952550309410111837520678921841693492093276635933344469518047961305411088165496041657338205640817450366946642974123063435844574734705624113227023159357151219624892025176542128577262379274721663270132840555157075966352243927617941607914195267255174092717184246217102878416757884160020234062273727782656151873558155482197943733937733743327956187352968281029383697195668534969491567998436937721724751171879889829272613713101036089320907949942712984541126922480053022264132306829947510827949009300560458335634992796936270166169732464031750451730913397046592699963523685789090157500849876322007332148476082156372801877748334194006056528072127732440544484830867010533065744083448540799436766603202421187849834314010616784573287551974768238302554166248009298265949289563012690873852677154765287090042788298909930845569109557748873136675148506464831864400997030317788719537942471238541649696295476980175213937391183611210496194656906228202773901797512210701885711814473418621699132245175455852394052621159150049802411508506260713655813360480309731435068744264810949789559423609604858685043228289355714120731413411981206219515324875920155658827378950001162076489304224485541530252041776667049844922697633184010938979721861809371031610468376702566035928717357509541461936576896412660072265432665838168796001176989213547256988171598850077122996309304542541235300819057644876758696999584187545681111189641632019538621053026590706841371853459267038084907122484629690248074479117605601098398045229815573848657805633203321048196814260788093269855107437596427819993687992881500042435753855268892731940564704464189707751824228559943261727583267396908857728068824308909724935241124322210955510633217834762432301136302230934562838894434477559994339905144543210610363347090057300843987023264776004821950950628756755159500204345990256504214445292822079919755321346369067746642732637134068281036371450473718318743165091352971286033815975393314767300061732900355659369874342371677552150245128841518522928308696239821429742449593395836831001521420506148974603414395218884804682752716818112516938157637232185063745951511027558760028732696901506372472223028726300890494632699557664231593347510483213671402355861861345490455223839584060496126062585934511557609351896239609965514960830048958436095650050763055771919328663241854003149578440907585743141682557166899384363709261884117338248699253304808520107325650138184519183379437710883599293570318267801045902157014682213082795599666220894207472141358338961132693631896124928092591258146872266630645965960916462974372602634263674609743911943511408799617577963959317524476776879838999934521422856628226390233632145567778566103593952453246010469343756208022066791049352158529805907531183201714461672667248850629680547840263310420005128265114050244855496141467469103794056930020458437024438329952346440061063046065122325438002861353721841944455499597960082579988698969428343800635293469504896075630950930376 j.val
  caps := ![cap_adv320B1Span9p39_1_0,cap_adv320B1Span9p39_0_0,cap_adv320B1Span9p39_0_2,cap_adv320B1Span9p39_1_3,cap_adv320B1Span9p39_0_3,cap_adv320B1Span9p39_0_1,cap_adv320B1Span9p39_0_4,cap_adv320B1Span9p39_0_9,cap_adv320B1Span9p39_1_8,cap_adv320B1Span9p39_0_5,cap_adv320B1Span9p39_0_8,cap_adv320B1Span9p39_0_6,cap_adv320B1Span9p39_0_10,cap_adv320B1Span9p39_0_7,cap_adv320B1Span9p39_1_14,cap_adv320B1Span9p39_1_15,cap_adv320B1Span9p39_1_16,cap_adv320B1Span9p39_1_17,cap_adv320B1Span9p39_1_18]
  extra := asRow 0 0

private def leaf_adv320B1Span9p39_1_0 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3593242245005646389562955338793530591318732745405047857081307380352780269691805478649896285956477312874129488931543016118534571557190191845814182518854916389874412969364409228111657137522521950656022798108610239859417404531468528365210595096228096 (-1761999786063152462543187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_1 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3570697505879560409160211560725836513780085193834478586938941507464007718082086757548324790254486539294930136272892349517330217584671350344665773010349407586049281379489201880390445157578827140667870490231389839839322851392770109583526331461366016 (-1750944681051918697568187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_2 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3538100891277495576957153462056945525242912801094696292886109456817734850460429303483479101074445265313498172542781833830018094388319793907853752606995768505873620737509581321479736887629330355302125342264030293175638030655311170234746112722956416 (-693984164906498979930231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_3 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3516130773504549204907718692616181873251822093882348765073305495353001069799342211484664338755641927187355835572247200520242085367077560766798896505486511994002353557267569254082886675959636911659246748900725070996949613744317403231620927398310149 (-689674821193150073880231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_4 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3568081925124400183746050693482239943864785233812823765137041041340510228800576339980619250591974999394383528223580294697479492744946402604009646777558307540863814044647028322430385201059937894993332274232615875122714683788726162498309614593835138 (-699864835432294096410231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_5 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3398660571615955551736964326970557868230650980657057967344492830489180441737024207340138952628685991488904410986370969029354221144579360829473834801018926557734839533141480536212324252040306377475000222206268716911565283535271941825772803335073922 (-3333167721011913883643187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_6 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3486742229205709272528115118380780060876406411660487281398339943693632493910802229409548098975373720107101505449718826224902736909611716686664363463836556975239357825067962939137998364612055798942577122593392932833165958326446232988630945882665224 (-341955199341661451601807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_7 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3499450032133552886830152433938679132377590201358516715202705118696936675526038012320313320528396684990324927462227160547942938656726620504044709163865838973706678581763300666236072603994890646424228380816778048928199767390248725673266302830735624 (-1716007441536091332963753/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_8 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3532877882456697167147889670017349173267575533158064099790967365966299525620775655373609933694977818326404827015146813072192887887670570718392763220114807448353354800861375684641467232783115309430317023019514007696852232694359865403795971607589128 (-1732399243442824722749883/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_9 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3500696716410119014129118922737458730043296691104000878841205534656714389358149364062807284374556024309061204481937297901406377719875533645047098445669000678904609785303135737249131612502648984166869517225890520545751231291115926348273862058274944 (-1716618743493104183313753/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_10 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3490731473027905926310197495550046288545110943836231253370702271248266030650275355625751435223329072478279545429779662229615876987212119557837605449348650684992789451533033908235897537886961107229624738172653688080267818204818501387303641347948812 (-1711732142890227388848219/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_11 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3416506496415234870580656559401165757541024327942365092497976679478728934114529328121775896685360862966901557922080300502846466142711176850980834235459207929809973100029186534457836994737976966654728184455671074147347693922226640023624663055614220 (-1675334811408617598572037/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_12 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3559045385080484872209583835569224391493079857156411896283498798628159527094698227424195034447325392447209564606544288678582492014831005202887889281488172414130830277967299715607252054782912170363987320265349809004747704092192135354312848747229445 (-349046174907370719634581/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_13 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3428275437701541984851002243601622105731261708165676886399983634669712690147032883925461913137122948883853267989274324146514448614022623532589265522942788420490008569052800679571897414191613543014182443729609420544092043015508183819424952102760577 (-85379199809176230302637/21287500000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_14 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3301008229560509124234072413847823968642018539861378572513120290431482049349750200906288222584342459802888854390182409782531348818154696001234126697608565822061673534511404400216785191687817910011983005273633292327044689705619429908150845456015489 (-3445080537181214820630363/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_15 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2999634632410922576255881033899200726592386497664722637819254194809460900672707187509647499103117002224651307710686220429354833519557871682847165126846626534277802433041673575167208801071340910935668499644850510884099759638725285198903057100534024 (-53560007329637144476809/13100000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_16 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3508111027520853752429309255861025483272989406320676068127756205831684277743504589634427946055369764042022190381626225728669772558883510752339994587172809334487475671777872332947018872827249298889722173575301390500419963945610186949372570258600197 (-137620355217123082608129/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_17 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3475883081185519824042634948497772959172509696969232214259098921219743556149571024660224372345152947575247368379995563064407975742763605922831308880903322811402037073427534542860813842409275840148579303263056795388643065506411896341117201438212225 (-3408902009466802967214657/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_18 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3592430362154580905997211981351275811665848429686263864704861109693831488345530931993491548745810630764588559374868937149236606319867839269046723027745191765804562439230222311094534792707578271910272120375119845807959297827414653582566520770179203 (-1761601701012917380082571/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_19 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 3403547158271069981226802978337399060026519678133366766267080403434843867365072825221806759664591954603771909215886467649817289920349467169971120718278759393018107178359121577303525577998467653743939300073648417356041964301383596341020711520854147 (-53028720333753308235861/13100000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_20 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2612014071424016161101812792906778645160506094763101511580733139987607931480778728925892582567440467899201125790791451899820285648783662690810351227639916703727211056819846933135895222747932781647653953168271628843317909925440508476975955475947792 (-1746859133644749600911763/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_21 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2816057969857140525552744051590856752878031785044669688793305910618138140526262715614263461544991290803279098810606965346298558321666650934435337055887639097777142706234014141662473989944329806618029657158036615678725161598090453798752408508633356 (-1741221350728922367675567/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_22 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2412204622625085237787365198541508203999100104522504127910321659773782237489510124707921990600953249958661717088762314412418676700730428787432725985379231085969378402719703149559846894207055500338172233890222277015927615805417464571413657068466444 (-133409789823408580676541/32750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_23 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2362219154775569955631202868931722644348974071340303016513331915954946217002937450358529016754589823903102366831692086968239287707499277900220950747898842712436612439878799793985161073913539848984948861929443654782329882121767550976084190598574348 (-867464862824650014366591/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_24 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2778736520043821966263857281863727289536536261405662287849126350055633539318036828859776712774029755743176644288303190780660722734629247791013962153593317649614970061204080605853096055306079547580189488762269425942644599810772119468784765852086403 (-1746933373163040307430019/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_25 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2458525104901133684548663252572047785113295298960379640687255510490209827918050388044072063755369001576361394855864979745440762656647925862455726076898978471336429765453589498864229171071539911697162829122888109768189116706207544166821189328748816 (-3504078817494090242822811/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_26 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2825258683709534612951455924908727009612931771195218784253050610678482102325171296440258862857790980485146647473672508079091820669907583017749125412153037714165705605939588557737010785251456737890396811694722276505672186806500786554433212743307532 (-1737510088015265004453231/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_27 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2136755301854074104213847085919746483193842111008503105788664813043756107234224757745043217158632201049260254550200294693454921749229849914232511669464546807480380788566544545725025522004158441967790630771893567481450704895992450882326350908846348 (-3517664813777108849019921/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_28 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2178418202095688476078882877091989686243901357333296200399408580061910882150701179782651236259758317902735069512077638244400301883734792908448258173920275556733422119309277469438326586861765887370320893052898621186203353119087761052700502628213004 (-1740011628172547211764493/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p39_1_29 : ReplayLeaf 158 19 := (decodeReplayLeaf 16 2178418202095688476078882877091989686237480293000351408520452293583785725088261800140617458740698140398165446577926337203559192399074643143943652276595867454656807065461778853091041755002207723194176394116156616397528727387523007249703381653496076 (-1740011661958441997444127/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p39_1 : ChartTree 158 19 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 0 false
                    (.split 2 false
                      (.leaf leaf_adv320B1Span9p39_1_0)
                      (.leaf leaf_adv320B1Span9p39_1_1))
                    (.leaf leaf_adv320B1Span9p39_1_2))
                  (.leaf leaf_adv320B1Span9p39_1_3))
                (.leaf leaf_adv320B1Span9p39_1_4))
              (.leaf leaf_adv320B1Span9p39_1_5))
            (.leaf leaf_adv320B1Span9p39_1_6))
          (.leaf leaf_adv320B1Span9p39_1_7))
        (.leaf leaf_adv320B1Span9p39_1_8))
      (.split 0 true
        (.leaf leaf_adv320B1Span9p39_1_9)
        (.split 2 true
          (.leaf leaf_adv320B1Span9p39_1_10)
          (.leaf leaf_adv320B1Span9p39_1_11))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv320B1Span9p39_1_12)
            (.leaf leaf_adv320B1Span9p39_1_13))
          (.split 1 false
            (.leaf leaf_adv320B1Span9p39_1_14)
            (.leaf leaf_adv320B1Span9p39_1_15)))
        (.split 0 true
          (.leaf leaf_adv320B1Span9p39_1_16)
          (.leaf leaf_adv320B1Span9p39_1_17)))
      (.split 0 true
        (.leaf leaf_adv320B1Span9p39_1_18)
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.split 0 true
                (.leaf leaf_adv320B1Span9p39_1_19)
                (.leaf leaf_adv320B1Span9p39_1_20))
              (.leaf leaf_adv320B1Span9p39_1_21))
            (.split 1 false
              (.leaf leaf_adv320B1Span9p39_1_22)
              (.leaf leaf_adv320B1Span9p39_1_23)))
          (.split 1 true
            (.split 1 false
              (.split 0 true
                (.leaf leaf_adv320B1Span9p39_1_24)
                (.leaf leaf_adv320B1Span9p39_1_25))
              (.split 2 false
                (.leaf leaf_adv320B1Span9p39_1_26)
                (.leaf leaf_adv320B1Span9p39_1_27)))
            (.split 1 false
              (.leaf leaf_adv320B1Span9p39_1_28)
              (.leaf leaf_adv320B1Span9p39_1_29))))))

private def supportIndex_adv320B1Span9p39_1 {n : ℕ} (start : ℕ) (h : start+n≤158)
    (j : Fin n) : Fin 158 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span9p39_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span9p39_1.support (supportIndex_adv320B1Span9p39_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p39_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span9p39_1.support (supportIndex_adv320B1Span9p39_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p39_1_through158 : ∀ j : Fin 30, ((model_adv320B1Span9p39_1.support (supportIndex_adv320B1Span9p39_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p39_1 : ∀ j, ((model_adv320B1Span9p39_1.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span9p39_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span9p39_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span9p39_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span9p39_1_through128 a
    rwa [hEq] at hValid
  by_cases ht158 : j.val<158
  · let a : Fin 30 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span9p39_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span9p39_1_through158 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span9p39_1_0_valid : leaf_adv320B1Span9p39_1_0.Valid model_adv320B1Span9p39_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span9p39_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_1_valid : leaf_adv320B1Span9p39_1_1.Valid model_adv320B1Span9p39_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p39_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_2_valid : leaf_adv320B1Span9p39_1_2.Valid model_adv320B1Span9p39_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span9p39_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_3_valid : leaf_adv320B1Span9p39_1_3.Valid model_adv320B1Span9p39_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span9p39_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_4_valid : leaf_adv320B1Span9p39_1_4.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span9p39_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_5_valid : leaf_adv320B1Span9p39_1_5.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p39_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_6_valid : leaf_adv320B1Span9p39_1_6.Valid model_adv320B1Span9p39_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span9p39_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_7_valid : leaf_adv320B1Span9p39_1_7.Valid model_adv320B1Span9p39_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p39_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_8_valid : leaf_adv320B1Span9p39_1_8.Valid model_adv320B1Span9p39_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span9p39_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_9_valid : leaf_adv320B1Span9p39_1_9.Valid model_adv320B1Span9p39_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span9p39_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_10_valid : leaf_adv320B1Span9p39_1_10.Valid model_adv320B1Span9p39_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span9p39_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_11_valid : leaf_adv320B1Span9p39_1_11.Valid model_adv320B1Span9p39_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span9p39_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_12_valid : leaf_adv320B1Span9p39_1_12.Valid model_adv320B1Span9p39_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span9p39_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_13_valid : leaf_adv320B1Span9p39_1_13.Valid model_adv320B1Span9p39_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span9p39_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_14_valid : leaf_adv320B1Span9p39_1_14.Valid model_adv320B1Span9p39_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span9p39_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_15_valid : leaf_adv320B1Span9p39_1_15.Valid model_adv320B1Span9p39_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span9p39_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_16_valid : leaf_adv320B1Span9p39_1_16.Valid model_adv320B1Span9p39_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv320B1Span9p39_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_17_valid : leaf_adv320B1Span9p39_1_17.Valid model_adv320B1Span9p39_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span9p39_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_18_valid : leaf_adv320B1Span9p39_1_18.Valid model_adv320B1Span9p39_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span9p39_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_19_valid : leaf_adv320B1Span9p39_1_19.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span9p39_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_20_valid : leaf_adv320B1Span9p39_1_20.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p39_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_21_valid : leaf_adv320B1Span9p39_1_21.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p39_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_22_valid : leaf_adv320B1Span9p39_1_22.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span9p39_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_23_valid : leaf_adv320B1Span9p39_1_23.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span9p39_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_24_valid : leaf_adv320B1Span9p39_1_24.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span9p39_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_25_valid : leaf_adv320B1Span9p39_1_25.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p39_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_26_valid : leaf_adv320B1Span9p39_1_26.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span9p39_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_27_valid : leaf_adv320B1Span9p39_1_27.Valid model_adv320B1Span9p39_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span9p39_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_28_valid : leaf_adv320B1Span9p39_1_28.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span9p39_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span9p39_1_29_valid : leaf_adv320B1Span9p39_1_29.Valid model_adv320B1Span9p39_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p39_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span9p39_1_29 (by decide +kernel)

private theorem valid_adv320B1Span9p39_1 : tree_adv320B1Span9p39_1.Valid model_adv320B1Span9p39_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p39_1_0_valid,leaf_adv320B1Span9p39_1_1_valid⟩,leaf_adv320B1Span9p39_1_2_valid⟩,leaf_adv320B1Span9p39_1_3_valid⟩,leaf_adv320B1Span9p39_1_4_valid⟩,leaf_adv320B1Span9p39_1_5_valid⟩,leaf_adv320B1Span9p39_1_6_valid⟩,leaf_adv320B1Span9p39_1_7_valid⟩,leaf_adv320B1Span9p39_1_8_valid⟩,⟨leaf_adv320B1Span9p39_1_9_valid,⟨leaf_adv320B1Span9p39_1_10_valid,leaf_adv320B1Span9p39_1_11_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv320B1Span9p39_1_12_valid,leaf_adv320B1Span9p39_1_13_valid⟩,⟨leaf_adv320B1Span9p39_1_14_valid,leaf_adv320B1Span9p39_1_15_valid⟩⟩,⟨leaf_adv320B1Span9p39_1_16_valid,leaf_adv320B1Span9p39_1_17_valid⟩⟩,⟨leaf_adv320B1Span9p39_1_18_valid,⟨⟨⟨⟨leaf_adv320B1Span9p39_1_19_valid,leaf_adv320B1Span9p39_1_20_valid⟩,leaf_adv320B1Span9p39_1_21_valid⟩,⟨leaf_adv320B1Span9p39_1_22_valid,leaf_adv320B1Span9p39_1_23_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span9p39_1_24_valid,leaf_adv320B1Span9p39_1_25_valid⟩,⟨leaf_adv320B1Span9p39_1_26_valid,leaf_adv320B1Span9p39_1_27_valid⟩⟩,⟨leaf_adv320B1Span9p39_1_28_valid,leaf_adv320B1Span9p39_1_29_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span9p39_1 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p39_1.orders model_adv320B1Span9p39_1.signs := by
    simpa only [model_adv320B1Span9p39_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p39_1.orders model_adv320B1Span9p39_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p39_1.orders model_adv320B1Span9p39_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p39_1.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p39_1_0_valid
    · exact cap_adv320B1Span9p39_0_0_valid
    · exact cap_adv320B1Span9p39_0_2_valid
    · exact cap_adv320B1Span9p39_1_3_valid
    · exact cap_adv320B1Span9p39_0_3_valid
    · exact cap_adv320B1Span9p39_0_1_valid
    · exact cap_adv320B1Span9p39_0_4_valid
    · exact cap_adv320B1Span9p39_0_9_valid
    · exact cap_adv320B1Span9p39_1_8_valid
    · exact cap_adv320B1Span9p39_0_5_valid
    · exact cap_adv320B1Span9p39_0_8_valid
    · exact cap_adv320B1Span9p39_0_6_valid
    · exact cap_adv320B1Span9p39_0_10_valid
    · exact cap_adv320B1Span9p39_0_7_valid
    · exact cap_adv320B1Span9p39_1_14_valid
    · exact cap_adv320B1Span9p39_1_15_valid
    · exact cap_adv320B1Span9p39_1_16_valid
    · exact cap_adv320B1Span9p39_1_17_valid
    · exact cap_adv320B1Span9p39_1_18_valid
  have hExtra : model_adv320B1Span9p39_1.extra.eval (chartPoint p X)≤model_adv320B1Span9p39_1.extra.bound := by
    simp only [model_adv320B1Span9p39_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p39_1.signs i (model_adv320B1Span9p39_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p39_1 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p39_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p39_1 valid_adv320B1Span9p39_1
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
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p39_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span9p39_1 p ha hb X h

#print axioms solution
