-- Prove2me | solution 1 for Hlawka320.advB1Span9p53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:47:19.817146+00:00
-- url     : https://prove2.me/submissions/2863cf9c-aeac-4edf-a372-383224da18d3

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
private def cap_adv320B1Span9p53_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_0_valid : cap_adv320B1Span9p53_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_1_valid : cap_adv320B1Span9p53_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_2_valid : cap_adv320B1Span9p53_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(1289179/100000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_3_valid : cap_adv320B1Span9p53_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_4_valid : cap_adv320B1Span9p53_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_5_valid : cap_adv320B1Span9p53_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_6_valid : cap_adv320B1Span9p53_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_7_valid : cap_adv320B1Span9p53_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_8_valid : cap_adv320B1Span9p53_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_9_valid : cap_adv320B1Span9p53_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_0_10_valid : cap_adv320B1Span9p53_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p53_0 : ChartReplay 128 50 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 11522484088722119718623319994851631984269147884767554245360120404496620272567989668967290607702924574012431460481076948943873755935408781537880364880445645984778370048721197109062346421090071057687050472217003958803596986506667806709007366264278405325317858345461577289222524733618044923861744631472928258048645395173534233492853371236957447719181511782485748304701725056839238923942409110908896732816501108704115855733160455674238978021648658401502472215113372077143100094890739030494495389766554583227853187447990138217684428561723182925310572698120022352433696411080605858453214843402450613687658514772048409776638360579719642784218240919583403609675498129033952437432256683867645702818573245360113095578429654613051923946537357458886770789939943156191586138282351989615819929982098833996796787657154362040130003825844782922064318972816112886585766633103611610716104231765261413456740741235297217366842355187616011583979774226102101467464805269921605869506949518286945399503933128548208766057692642416086674008674762986650479426649463215890516217544048712402651881157318920362614694355333806727096951338009727540322371819062746557900120043964526934460747557992657313599579873247301284970481255510704379713723847397096588982627199946969946867000296510717346013035363441795629596170230983477732 j.val
  caps := ![cap_adv320B1Span9p53_0_0,cap_adv320B1Span9p53_0_1,cap_adv320B1Span9p53_0_2,cap_adv320B1Span9p53_0_3,cap_adv320B1Span9p53_0_4,cap_adv320B1Span9p53_0_5,cap_adv320B1Span9p53_0_6,cap_adv320B1Span9p53_0_7,cap_adv320B1Span9p53_0_8,cap_adv320B1Span9p53_0_9,cap_adv320B1Span9p53_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span9p53_0_0 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3593761204066430352197264082809546820289496272700289632421688448991603455126831417158386670826697565652593994854101061531354420639598955159236535180290355314046650948398540402882542845348725414761299727495671924680778571797776265499381580010279042 (-881127152679110719244403/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_1 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3521177991585474602234165290859951637051074300088025363011301627602497621773362733606648667767856501085946322089776786607598969681126697657374603034488299397936509279308759233063992788636630416967010583140731362170451487122806912987081562373218434 (-138132963156484936655481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_2 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3498451496972229471494856823651715900472920135194888569144599482834323719463505162208310419723696885922658991541238239251537092627263334317706634363608229794123872041948397151323719945840330375905122377348906388931728544155549300782564479636385922 (-214439728125379929403623/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_3 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3568972495755160514318263402811986303487708970286526406318613736845645654624703424072015788700609572415261898455909526597077911395608659636986631413066632492455037949570008413203710379647004245775897824419625950630686945907725299965978053059403906 (-1750098789007834958318187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_4 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3366883627897438844838454696740702143692395322971593457075800834262270475558447713675639414536002826714282464562690606166909239140352533009658987419906328908363629274208875784353960189563394281403762532024439157378723201442900926597176500582744192 (-3302003009096617066643187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_5 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 2989588122602808472991564328641765643265740968173719024498103785601642307289746844706363082096400399152976370342739447181288588000699201129593550734355239690966076696392491263273034406321731318903736503722728971134907011141713391861116114352423042 (-293197807770111944196807/85150000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_6 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3514558737008134637144370529217368651052737969447358944405111151434706176934522404718476987986835583794219522049023910006844500185684312356761880497301543901067578161236604099262428578141992522221892407982017266353148311742917769344213689727668354 (-107713511804731264966197/26609375000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_7 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3563542882674668428014545420238794753046605327510449811635399076112678756026559832791911528495921769644503511188372174039444094821742789573968327852475599741791195292425871568564064512250704099045592092276948129047183124656904324677599503885893762 (-3494872571969130598252623/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_8 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3549668125127208377223097433803289150678946622553804567356239019741017427290316185911202280544640139970191765922690665979274996653830231008996120038078142615039407674160100423268196430801168894291185761975077554994594155253379798267204292134785154 (-1740632598497225036249883/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_0_9 : ReplayLeaf 50 11 := (decodeReplayLeaf 16 3500908373774499970099192898873214493226475922240550631932613145817844053383951628847895749216409690614986602291673415896290151371709533107940302378366692163043142153801369041122530655992065621294506382315566440942528907574165122105686013241761922 (-686689011878012761501347/170300000000000000000000:ℚ) true)

private def tree_adv320B1Span9p53_0 : ChartTree 50 11 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.leaf leaf_adv320B1Span9p53_0_0)
                    (.leaf leaf_adv320B1Span9p53_0_1))
                  (.leaf leaf_adv320B1Span9p53_0_2))
                (.leaf leaf_adv320B1Span9p53_0_3))
              (.leaf leaf_adv320B1Span9p53_0_4))
            (.leaf leaf_adv320B1Span9p53_0_5))
          (.leaf leaf_adv320B1Span9p53_0_6))
        (.leaf leaf_adv320B1Span9p53_0_7))
      (.leaf leaf_adv320B1Span9p53_0_8))
    (.leaf leaf_adv320B1Span9p53_0_9)

private theorem support_adv320B1Span9p53_0 : ∀ j, ((model_adv320B1Span9p53_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p53_0_0_valid : leaf_adv320B1Span9p53_0_0.Valid model_adv320B1Span9p53_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span9p53_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_1_valid : leaf_adv320B1Span9p53_0_1.Valid model_adv320B1Span9p53_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p53_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_2_valid : leaf_adv320B1Span9p53_0_2.Valid model_adv320B1Span9p53_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span9p53_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_3_valid : leaf_adv320B1Span9p53_0_3.Valid model_adv320B1Span9p53_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p53_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_4_valid : leaf_adv320B1Span9p53_0_4.Valid model_adv320B1Span9p53_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p53_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_5_valid : leaf_adv320B1Span9p53_0_5.Valid model_adv320B1Span9p53_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span9p53_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_6_valid : leaf_adv320B1Span9p53_0_6.Valid model_adv320B1Span9p53_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span9p53_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_7_valid : leaf_adv320B1Span9p53_0_7.Valid model_adv320B1Span9p53_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p53_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_8_valid : leaf_adv320B1Span9p53_0_8.Valid model_adv320B1Span9p53_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p53_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_0_9_valid : leaf_adv320B1Span9p53_0_9.Valid model_adv320B1Span9p53_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span9p53_0_9 (by decide +kernel)

private theorem valid_adv320B1Span9p53_0 : tree_adv320B1Span9p53_0.Valid model_adv320B1Span9p53_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p53_0_0_valid,leaf_adv320B1Span9p53_0_1_valid⟩,leaf_adv320B1Span9p53_0_2_valid⟩,leaf_adv320B1Span9p53_0_3_valid⟩,leaf_adv320B1Span9p53_0_4_valid⟩,leaf_adv320B1Span9p53_0_5_valid⟩,leaf_adv320B1Span9p53_0_6_valid⟩,leaf_adv320B1Span9p53_0_7_valid⟩,leaf_adv320B1Span9p53_0_8_valid⟩,leaf_adv320B1Span9p53_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span9p53_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p53_0.orders model_adv320B1Span9p53_0.signs := by
    simpa only [model_adv320B1Span9p53_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p53_0.orders model_adv320B1Span9p53_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p53_0.orders model_adv320B1Span9p53_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p53_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p53_0_0_valid
    · exact cap_adv320B1Span9p53_0_1_valid
    · exact cap_adv320B1Span9p53_0_2_valid
    · exact cap_adv320B1Span9p53_0_3_valid
    · exact cap_adv320B1Span9p53_0_4_valid
    · exact cap_adv320B1Span9p53_0_5_valid
    · exact cap_adv320B1Span9p53_0_6_valid
    · exact cap_adv320B1Span9p53_0_7_valid
    · exact cap_adv320B1Span9p53_0_8_valid
    · exact cap_adv320B1Span9p53_0_9_valid
    · exact cap_adv320B1Span9p53_0_10_valid
  have hExtra : model_adv320B1Span9p53_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p53_0.extra.bound := by
    simp only [model_adv320B1Span9p53_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p53_0.signs i (model_adv320B1Span9p53_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p53_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p53_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p53_0 valid_adv320B1Span9p53_0
private def cap_adv320B1Span9p53_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_1_valid : cap_adv320B1Span9p53_1_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_2_valid : cap_adv320B1Span9p53_1_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_3_valid : cap_adv320B1Span9p53_1_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_3) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_4_valid : cap_adv320B1Span9p53_1_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_7_valid : cap_adv320B1Span9p53_1_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_7) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_14_valid : cap_adv320B1Span9p53_1_14.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_14) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_15 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(609477/10000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_15_valid : cap_adv320B1Span9p53_1_15.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_15) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3336748673337/5000000000000:ℚ),(39167527/100000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_17_valid : cap_adv320B1Span9p53_1_17.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_17) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_18 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(14235457/50000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_18_valid : cap_adv320B1Span9p53_1_18.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_18) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_19 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(49864141/100000000:ℚ),(1396433/4000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_19_valid : cap_adv320B1Span9p53_1_19.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_19) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_20 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(39167527/100000000:ℚ),(14235457/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_20_valid : cap_adv320B1Span9p53_1_20.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_20) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_21 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(1396433/4000000:ℚ),(49864141/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_21_valid : cap_adv320B1Span9p53_1_21.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_21) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_22 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3158849382247/5000000000000:ℚ),(49864141/100000000:ℚ),(24890271/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_22_valid : cap_adv320B1Span9p53_1_22.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_22) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p53_1_23 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5184572966119/10000000000000:ℚ),(22465689/50000000:ℚ),(22465689/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p53_1_23_valid : cap_adv320B1Span9p53_1_23.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p53_1_23) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p53_1 : ChartReplay 128 183 24 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 1509446188278078794082804524957541145473658483788991877308944446822389041323038582663558117897980302672815968167090006192943601587302169604279218382676357714574866230996365908657666589872568704481674148375750791575764129703341543952573475486644067488215331794693516404294394719247734977718803980248900210756453839076466298593708990222674592138724142446797119144775793390876428443955302326964370518382389313875107871145529786980335992986166444581217575842658626680879089336751813862393312589857187629331622587309289333686010311004042097817305726127999050232676215517066340432822639198968620859245346435223935148712938224459072183118147520251655346016281267128082933148386967623844632503955811395779777354949347153134698026495088421910361195137054607420774696370974453798500170209303202546377307445572088058927356590850121710421216869966398215810240588545039216556178683665412971119907077539496975318342914122077901932625281416622069030448369024267790853118844220133940787477694818782664538580902007623001261020971120488169764380172097254939708053217264682295382901412531840850934064631929742680031866312715476077999975900841871029323671121640311873447303291354776202455867402344109620492614172392923103271081045972066897767048937303699795409505456952272562048208929214022195839167403480939702621756655436877210680160392588124816585759955275930733352524646017566077698529085452908858858035430022477222303355383816879821150415285244795598434771156223021757031119541740437984148456397094960170894947317066728332128517733696841085644423290124548904555283002042559272196876234562572710275415081074926870112815421350598180864640461130681794183867972626878575911804107746240929272460132725882897013157684912377541096838520272528843437822453123411386636831253649755500448891912822789343384917786020904925920602145838770008228498930235363014866078821935139684634016282643423696211596196808232863301037589927698449017807980534455726282661697074083615552285077779418294598858810011087674870658580086803404817969391932740942974465946304230454349695668352266964373416883395686768646421897784961098960680686416567125703922456412525190178375133727413618857563762911531200582092291281253881067353467561801064056310089820511796518656160630971955570633975980891425496414823719992375989407197302952811906894378374603472626591678654009298222952750588553511430433733271318474173914608864461355221730407160116382317339815935950572682472028533061190486189606975164622106058615173173928156027409989846847072332997566698717761960691968510454032286618315664419086038483593706844134584784149477399948095351143548036924375887910011210918712355567715310630778321861190145721048512842991143563776373816983918642066764123434169265286958611316623387911231360364726885900590047641470369458103770403364781220934098368350160119921303378170941619497301029953831496943453586999977702500985700880995929910326660918916801516108103819896701226397614525825367272603345701439710089120702264940692815215847832039393144125046545112658134538020996834158137165642502108602934106059736386778243653226896568472315674269912009390305757187500999442317679341537507965395350059133154918156854597127017648879634613816409776051541011231973855057778467966885403849723117548060040911248640488381329238292701553925593147313252789210382878806757956816388594118767508479619055268062111214444941407173601955561156182121609190750339425759410505870714010540532290204597817070132311957421625211827698440934084870068871161866952424835489414373785161564708532273810608220967940804212609015505508138494359378005055585202265679219850382760975001107066129380005505989178905904835690309676558902094989999578824007649679765155983435101213864573212941113900235194441639309757788545926133698679047911254004129387143118201041101580683801927689002246069158548797993902325890808233479695058353085673003344786642848343551534342142609797096419879185059140359881312485891896136980825305158261507223295785642758670050190719733760385946809980481559939371500333458023368471770847213225106231806369646311147699167270256243085730686763409640167209034965262347897470885223875679864467698760507248528340092347172385465243058868636647811068096683850945372469710073875330993333175947554921988908927077331934064984212786920257475411047368464786266245975036468981488131285872841935262906795713898618699206995107646538929634171530451363441714244486279915024891579389261259298135318942179909490579998224079337829271101796138374782617197129015410268348002369845036928482678259804919520947887638791572129379655690233572511480444286296454052110097336791888840696091073268952122271081471501635138077535471274878859263527478044225801635377247698198518201168845123192720110918828608221233574688796231700431364373628941982354340686351904 j.val
  caps := ![cap_adv320B1Span9p53_0_0,cap_adv320B1Span9p53_1_1,cap_adv320B1Span9p53_1_2,cap_adv320B1Span9p53_1_3,cap_adv320B1Span9p53_1_4,cap_adv320B1Span9p53_0_1,cap_adv320B1Span9p53_0_3,cap_adv320B1Span9p53_1_7,cap_adv320B1Span9p53_0_4,cap_adv320B1Span9p53_0_2,cap_adv320B1Span9p53_0_6,cap_adv320B1Span9p53_0_5,cap_adv320B1Span9p53_0_7,cap_adv320B1Span9p53_0_8,cap_adv320B1Span9p53_1_14,cap_adv320B1Span9p53_1_15,cap_adv320B1Span9p53_0_9,cap_adv320B1Span9p53_1_17,cap_adv320B1Span9p53_1_18,cap_adv320B1Span9p53_1_19,cap_adv320B1Span9p53_1_20,cap_adv320B1Span9p53_1_21,cap_adv320B1Span9p53_1_22,cap_adv320B1Span9p53_1_23]
  extra := asRow 0 0

private def leaf_adv320B1Span9p53_1_0 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3592883995511467580243443834113771239423637532871233576308618611424601050020479421677086391404404422526997143267564781235586097002727528650867057355037831255223930629132654673309846160462851214191147022695452161189100683220209127831084253781676162 (-1761824156161819201493187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_1 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3588354902989522616275685255470683387995482016793067660760028210423071833305412641810804462809596966182851021042655380487332282087958019465650491637458829459054698236703157281012657019568969831208408082451535263845017284517170343210060537078988928 (-879801628874051495520579/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_2 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3587647780896460416140862017142770217648263952391297388604208013477992514399993077281340606988320399315310383884249409015715911193239932191525678631091530264174205589250598387892788000437387643362116447522929454583886815822254233129484998659321984 (-3518512946235114660189129/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_3 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3547688844858692306145933368712116862601397364916696153831068650929218034050021302938985851220903228206010101678112047255535772661786458448905428948536041554294137121543367499417593844136029954663086588700523310148687690270313817972584798801887362 (-869831042527484287945053/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_4 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3582794013374883036311015877166565528199264857624580567153667372951674839468761512247515402496192811395204278393645734401271882401009499806925670293874358390961233542140431203418647923820716538657256200573863791121566050045710693183789597055172736 (-140550107812572160553481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_5 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3581195461102325554753314412035516208526978741082913683883971813928762398927274651973753072193657795753631269161153912241520382668990591878031058168571998086610133226523044578090964500529914073478565756253097920618738373559977425316180628722544770 (-1756092502165061841068187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_6 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3579025465202256219374100625911148191537170987390590482434673430113183364644886216940953560333194405526226358926698100435407550478744662192715261864770274101976249568267485822447313274360779169035934638981533683579912325213738156290483068871245952 (-702011363685178305240231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_7 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3340120536140752017825451681330101891480248254599789598644838974112041830632075623937827313499944121414626364258367294020030300817189619947455538014208610745168707590903495941368551348401645581000724051481887171568178146464400052310230248625385600 (-3275755592996070850170927/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_8 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2984842996832010116826171541700247773039795081204146965275198334815758349265408282403369488980181747430423437793198771782135548179473664785765660013311501297882762394340145018070327673779042909400889460105856039540563774366201755305762881712103554 (-2927324418125063657843187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_9 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3437527646337270765822393359133808102766793301805623417749403052007567743782148070185272643191460686920156106426307074372110483915500494164810003527753528945583820725689328955968190580587222786562103507697636362340160411489072941002577318909317254 (-1685642860931587213604913/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_10 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3547430954191114336780024300300052829829663320328496304379958158223351951132873340272471782834418132391923015966614844797454609362579134539046387429619197193182226489901450965185434793691530934226780824148502344041763184955104211928675056650838146 (-3479071149875939229870771/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_11 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3572519202213236730014700590449956251645040708963155629087762605034982500425200284860234131356371497513582361100374366182100435044176843836286816650011230469747369389788681890107316810651071855906305164621202247950841430973009208470746597282705538 (-1751837970315065228774883/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_12 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3530219167983174833420282182038099880479797519233052542280600034843501527065577690280241867969692539508794878138919873107996553048309268492922261094693700005355614270396115084302897849480786908914253455638568662177990485519014986347213679422902402 (-138487638756976092888129/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_13 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3493394042447272502193431881143360820929670145646434665812177316536831137388701967153868726083799780776414321786438469584149224374559709229121724629880460810755976589018573070346971578530347750711368402272268710440587881425309875830925540419039362 (-3426075564968909647753467/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_14 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3559484744718976363607511099832311170482285403136152673287231553021725318570296511501673275725937398673377680432923291074629922546284458896959157005806232076801859565398577092240738548593038396845664201050067661915045631882259836399332259239608450 (-1745446338800564698454913/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_15 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3486758977382586453134078449130802476100532180748605249300210891200816014897849403775904009669488555493546438274906124485787249205445139977296620614608965124114247250434205381976660339662286913195510269254151182593068393602764392657058125655859330 (-3419568362590118598502623/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_16 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3494914453925694017537873963070092405733956383229322239547878993986435151237519479186633327410747730604799646010380830470988884023957675508949397660494541603267286168533791593965130519539873839987082782485497077101501768185123071765057136367464977 (-3427566588976094351621373/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_17 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3488157385034431719293005732419374926884067369930659128032912915435286299001827216818231861977520372171991606184114102478036995531377295107959753446760585005588567782518590857730864337097816980636747664660555840929476215483761110769996471886115345 (-1710469891719025648343889/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_18 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3099205695619430587098797045121382406589661497654215568741050242825586712250818661766382203174082068607526470422311116958692236064142728325556658111319157179424937622411928648112988453090265447748439521679417838627699244219422461671168409083879554 (-3485876518458821103885963/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_19 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2945520699890993734207973952589132653232700083270518014703588214890834155129930310747650129880839708080438766086412563419291638060805741424253325954171401266976857940754868160604668501746751703005413058749515593676093100685444107790716443675422992 (-270819245393403521491227/65500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_20 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3452253930165354479120989972486921850875807292533210011759221197105395504576411390992230002349627548084095580466116615075340046092480788066827186584267257326913035667616658345190798414849173718332765350809667341039149109106514839677512491670749314 (-697869274774291546074903/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_21 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2193595905291492147597555502298639484771999603483573790611476141790572434758370867739676616096050272852344878006552769821501588208234494860615185138058698290168669494580254314068503892694232983238472658703912712486414331295330816628585769743941762 (-219907614708055838740929/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_22 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 3046766320317821975353159363066903555908364712643959642046687768695339711454534805351219128236265126839341673341951378530376120717252787846374376097279966705433283458916008544206006389225611336385496198711618543347016359410007971538396945100337280 (-86696635823527802860137/21287500000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_23 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2427743622806039016936440385714443827290851193158573619382805693664546768627965889276222153820542825012061173521282802561017946491565977351817448813589466253189706167474638618997523270176092155287727775061454798449085656305342879973386125234995330 (-1755685734026950220141817/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_24 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2647789974470133024866980039374156886739040045228781952562026829321410029071747140813719660927888810778739391324116146964635644259621639412818856128969769012146135647868358173089640145223112578187605883253416864371073934888666904343585726788788354 (-3358394560926987610507023/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_25 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2819693392163491969548622566598685954189210790863389935214789843819286258168926738966105372663642812184824913612039438757840464903974687935355606416222965247867224618898564974048954494112407505841188283558096632516870557043198383668731804421611650 (-3483136597491246491693187/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_26 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2630078998822325704687586290604026976534865247934841743904365379411976193506940229238723020203742060093980952865862417011634395652965374926155906899399850990727683856023854549313016208543662051217054794918083603519936153791452033071999220141691010 (-3505893321487136775004503/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_27 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2320771532421798419286282787158366796244029638409280517906144692960612976664297706541100229749446163695327798938580289399548842496460206114405418180017500231012074827075671256175460950122550979619054250117290285704794057603405649419923077980713216 (-1744842360484650490461573/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_28 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2474913182951161962635892173030463826593102351731941870646495907339108977253546635666886722191213851319993683053222681652191050269799972863358326453940737168662277753784384768180166946329001089543784211085800123327780679135197797672098958523359362 (-1752644313937749422649009/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_29 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 1609213829274764894981909171446521687280619312374126856096795705604186066425076632376077746351745228647690272788685510367602592494102954372840851350257243061927442178203111282639199261683328537401663756179590985636701779917585026948321359969927298 (-1739656773887782215747159/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_30 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 1734958854746042336037580097852386897209580490142627571053232255381768470959173546414351424052851605911620374750217097774061238903299440918561489797380051411283818145579095675090015662035762035989820879216202736336296573072613403281679829012594818 (-3487022896639270773970779/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_31 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 1810503681465521284337234217285663177094557287205245897486890544362773439722553816771254416882327866886350611574265654794836104849513483012738131838100868793053443903118579090112691968190388277423663013672920023573052829698727720098170565557874956 (-3465413300770221293858181/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p53_1_32 : ReplayLeaf 183 24 := (decodeReplayLeaf 16 2770518582959268178230327899045229789692487077544955284065091928323861373002019966530088835490453154459927504280880124758663299235486301321912287794101645109569358079777365753289261604920334333194711845023083253430293059928168318141728908871434370 (-3524487525407138403215139/851500000000000000000000:ℚ) true)

private def tree_adv320B1Span9p53_1 : ChartTree 183 24 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.split 1 true
                        (.split 2 false
                          (.leaf leaf_adv320B1Span9p53_1_0)
                          (.leaf leaf_adv320B1Span9p53_1_1))
                        (.leaf leaf_adv320B1Span9p53_1_2))
                      (.leaf leaf_adv320B1Span9p53_1_3))
                    (.leaf leaf_adv320B1Span9p53_1_4))
                  (.leaf leaf_adv320B1Span9p53_1_5))
                (.leaf leaf_adv320B1Span9p53_1_6))
              (.leaf leaf_adv320B1Span9p53_1_7))
            (.leaf leaf_adv320B1Span9p53_1_8))
          (.leaf leaf_adv320B1Span9p53_1_9))
        (.leaf leaf_adv320B1Span9p53_1_10))
      (.split 2 true
        (.leaf leaf_adv320B1Span9p53_1_11)
        (.split 1 true
          (.leaf leaf_adv320B1Span9p53_1_12)
          (.leaf leaf_adv320B1Span9p53_1_13))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B1Span9p53_1_14)
          (.leaf leaf_adv320B1Span9p53_1_15))
        (.split 2 true
          (.leaf leaf_adv320B1Span9p53_1_16)
          (.leaf leaf_adv320B1Span9p53_1_17)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B1Span9p53_1_18)
          (.leaf leaf_adv320B1Span9p53_1_19))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv320B1Span9p53_1_20)
                (.leaf leaf_adv320B1Span9p53_1_21))
              (.split 2 false
                (.leaf leaf_adv320B1Span9p53_1_22)
                (.leaf leaf_adv320B1Span9p53_1_23)))
            (.leaf leaf_adv320B1Span9p53_1_24))
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.leaf leaf_adv320B1Span9p53_1_25)
                  (.leaf leaf_adv320B1Span9p53_1_26))
                (.leaf leaf_adv320B1Span9p53_1_27))
              (.split 2 false
                (.leaf leaf_adv320B1Span9p53_1_28)
                (.split 1 true
                  (.split 2 true
                    (.leaf leaf_adv320B1Span9p53_1_29)
                    (.leaf leaf_adv320B1Span9p53_1_30))
                  (.leaf leaf_adv320B1Span9p53_1_31))))
            (.leaf leaf_adv320B1Span9p53_1_32)))))

private def supportIndex_adv320B1Span9p53_1 {n : ℕ} (start : ℕ) (h : start+n≤183)
    (j : Fin n) : Fin 183 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span9p53_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span9p53_1.support (supportIndex_adv320B1Span9p53_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p53_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span9p53_1.support (supportIndex_adv320B1Span9p53_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p53_1_through183 : ∀ j : Fin 55, ((model_adv320B1Span9p53_1.support (supportIndex_adv320B1Span9p53_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span9p53_1 : ∀ j, ((model_adv320B1Span9p53_1.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span9p53_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span9p53_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span9p53_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span9p53_1_through128 a
    rwa [hEq] at hValid
  by_cases ht183 : j.val<183
  · let a : Fin 55 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span9p53_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span9p53_1_through183 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span9p53_1_0_valid : leaf_adv320B1Span9p53_1_0.Valid model_adv320B1Span9p53_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span9p53_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_1_valid : leaf_adv320B1Span9p53_1_1.Valid model_adv320B1Span9p53_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span9p53_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_2_valid : leaf_adv320B1Span9p53_1_2.Valid model_adv320B1Span9p53_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p53_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_3_valid : leaf_adv320B1Span9p53_1_3.Valid model_adv320B1Span9p53_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span9p53_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_4_valid : leaf_adv320B1Span9p53_1_4.Valid model_adv320B1Span9p53_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span9p53_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_5_valid : leaf_adv320B1Span9p53_1_5.Valid model_adv320B1Span9p53_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span9p53_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_6_valid : leaf_adv320B1Span9p53_1_6.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span9p53_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_7_valid : leaf_adv320B1Span9p53_1_7.Valid model_adv320B1Span9p53_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p53_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_8_valid : leaf_adv320B1Span9p53_1_8.Valid model_adv320B1Span9p53_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span9p53_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_9_valid : leaf_adv320B1Span9p53_1_9.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p53_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_10_valid : leaf_adv320B1Span9p53_1_10.Valid model_adv320B1Span9p53_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span9p53_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_11_valid : leaf_adv320B1Span9p53_1_11.Valid model_adv320B1Span9p53_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span9p53_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_12_valid : leaf_adv320B1Span9p53_1_12.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B1Span9p53_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_13_valid : leaf_adv320B1Span9p53_1_13.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B1Span9p53_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_14_valid : leaf_adv320B1Span9p53_1_14.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span9p53_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_15_valid : leaf_adv320B1Span9p53_1_15.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p53_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_16_valid : leaf_adv320B1Span9p53_1_16.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B1Span9p53_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_17_valid : leaf_adv320B1Span9p53_1_17.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span9p53_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_18_valid : leaf_adv320B1Span9p53_1_18.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span9p53_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_19_valid : leaf_adv320B1Span9p53_1_19.Valid model_adv320B1Span9p53_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p53_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_20_valid : leaf_adv320B1Span9p53_1_20.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B1Span9p53_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_21_valid : leaf_adv320B1Span9p53_1_21.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p53_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_22_valid : leaf_adv320B1Span9p53_1_22.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span9p53_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_23_valid : leaf_adv320B1Span9p53_1_23.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span9p53_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_24_valid : leaf_adv320B1Span9p53_1_24.Valid model_adv320B1Span9p53_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span9p53_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_25_valid : leaf_adv320B1Span9p53_1_25.Valid model_adv320B1Span9p53_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_adv320B1Span9p53_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_26_valid : leaf_adv320B1Span9p53_1_26.Valid model_adv320B1Span9p53_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span9p53_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_27_valid : leaf_adv320B1Span9p53_1_27.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span9p53_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_28_valid : leaf_adv320B1Span9p53_1_28.Valid model_adv320B1Span9p53_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span9p53_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_29_valid : leaf_adv320B1Span9p53_1_29.Valid model_adv320B1Span9p53_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv320B1Span9p53_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_30_valid : leaf_adv320B1Span9p53_1_30.Valid model_adv320B1Span9p53_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p53_1_30 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_31_valid : leaf_adv320B1Span9p53_1_31.Valid model_adv320B1Span9p53_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span9p53_1_31 (by decide +kernel)
private theorem leaf_adv320B1Span9p53_1_32_valid : leaf_adv320B1Span9p53_1_32.Valid model_adv320B1Span9p53_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p53_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span9p53_1_32 (by decide +kernel)

private theorem valid_adv320B1Span9p53_1 : tree_adv320B1Span9p53_1.Valid model_adv320B1Span9p53_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p53_1_0_valid,leaf_adv320B1Span9p53_1_1_valid⟩,leaf_adv320B1Span9p53_1_2_valid⟩,leaf_adv320B1Span9p53_1_3_valid⟩,leaf_adv320B1Span9p53_1_4_valid⟩,leaf_adv320B1Span9p53_1_5_valid⟩,leaf_adv320B1Span9p53_1_6_valid⟩,leaf_adv320B1Span9p53_1_7_valid⟩,leaf_adv320B1Span9p53_1_8_valid⟩,leaf_adv320B1Span9p53_1_9_valid⟩,leaf_adv320B1Span9p53_1_10_valid⟩,⟨leaf_adv320B1Span9p53_1_11_valid,⟨leaf_adv320B1Span9p53_1_12_valid,leaf_adv320B1Span9p53_1_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span9p53_1_14_valid,leaf_adv320B1Span9p53_1_15_valid⟩,⟨leaf_adv320B1Span9p53_1_16_valid,leaf_adv320B1Span9p53_1_17_valid⟩⟩,⟨⟨leaf_adv320B1Span9p53_1_18_valid,leaf_adv320B1Span9p53_1_19_valid⟩,⟨⟨⟨⟨leaf_adv320B1Span9p53_1_20_valid,leaf_adv320B1Span9p53_1_21_valid⟩,⟨leaf_adv320B1Span9p53_1_22_valid,leaf_adv320B1Span9p53_1_23_valid⟩⟩,leaf_adv320B1Span9p53_1_24_valid⟩,⟨⟨⟨⟨leaf_adv320B1Span9p53_1_25_valid,leaf_adv320B1Span9p53_1_26_valid⟩,leaf_adv320B1Span9p53_1_27_valid⟩,⟨leaf_adv320B1Span9p53_1_28_valid,⟨⟨leaf_adv320B1Span9p53_1_29_valid,leaf_adv320B1Span9p53_1_30_valid⟩,leaf_adv320B1Span9p53_1_31_valid⟩⟩⟩,leaf_adv320B1Span9p53_1_32_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span9p53_1 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p53_1.orders model_adv320B1Span9p53_1.signs := by
    simpa only [model_adv320B1Span9p53_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p53_1.orders model_adv320B1Span9p53_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p53_1.orders model_adv320B1Span9p53_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p53_1.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p53_0_0_valid
    · exact cap_adv320B1Span9p53_1_1_valid
    · exact cap_adv320B1Span9p53_1_2_valid
    · exact cap_adv320B1Span9p53_1_3_valid
    · exact cap_adv320B1Span9p53_1_4_valid
    · exact cap_adv320B1Span9p53_0_1_valid
    · exact cap_adv320B1Span9p53_0_3_valid
    · exact cap_adv320B1Span9p53_1_7_valid
    · exact cap_adv320B1Span9p53_0_4_valid
    · exact cap_adv320B1Span9p53_0_2_valid
    · exact cap_adv320B1Span9p53_0_6_valid
    · exact cap_adv320B1Span9p53_0_5_valid
    · exact cap_adv320B1Span9p53_0_7_valid
    · exact cap_adv320B1Span9p53_0_8_valid
    · exact cap_adv320B1Span9p53_1_14_valid
    · exact cap_adv320B1Span9p53_1_15_valid
    · exact cap_adv320B1Span9p53_0_9_valid
    · exact cap_adv320B1Span9p53_1_17_valid
    · exact cap_adv320B1Span9p53_1_18_valid
    · exact cap_adv320B1Span9p53_1_19_valid
    · exact cap_adv320B1Span9p53_1_20_valid
    · exact cap_adv320B1Span9p53_1_21_valid
    · exact cap_adv320B1Span9p53_1_22_valid
    · exact cap_adv320B1Span9p53_1_23_valid
  have hExtra : model_adv320B1Span9p53_1.extra.eval (chartPoint p X)≤model_adv320B1Span9p53_1.extra.bound := by
    simp only [model_adv320B1Span9p53_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p53_1.signs i (model_adv320B1Span9p53_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p53_1 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p53_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p53_1 valid_adv320B1Span9p53_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p53_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span9p53_1 p ha hb X h

#print axioms solution
