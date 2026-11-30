-- Prove2me | solution 1 for Hlawka320.advB1Span3p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:58:06.668684+00:00
-- url     : https://prove2.me/submissions/ad521134-7df0-43e2-8101-d5242015df6f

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
private def cap_adv320B1Span3p10_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_0_valid : cap_adv320B1Span3p10_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_1_valid : cap_adv320B1Span3p10_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_2_valid : cap_adv320B1Span3p10_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_3_valid : cap_adv320B1Span3p10_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_4_valid : cap_adv320B1Span3p10_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_5_valid : cap_adv320B1Span3p10_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p10_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p10_0_6_valid : cap_adv320B1Span3p10_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p10_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p10_0 : ChartReplay 128 39 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 19458548461161908848718381406216287764371081026768127909457259099467178640184327849830431876639213811817856309516515215213674449208711661557064195996457356998658646157796467602415795163380247454935633468534453854575887252948084856485749594553689315005054635434368402620940721753027948652891301897345320461589469816356599417817626348141098060129209480523299611757391492496793228711225475480576908683474615267915379892892099481173358374654827464206571446204085636124679106419843751351297151771509604623705342654546057955362266562678579770286732756169879332406815181096731786074759790841871039481485036431149160158696354105724575607314885682780353942558196112168434046657500546424457303244140261897666466005193151506425441936888922039981219064405533992545272965807730363679796533807002956719738408839052767955702756151468030915682965968741591099918312583559479599150855025699912635045270213484337620082280087516490362038429154244713541780864572226384975451484626811104855765281605769564430753790796673005894168447 j.val
  caps := ![cap_adv320B1Span3p10_0_0,cap_adv320B1Span3p10_0_1,cap_adv320B1Span3p10_0_2,cap_adv320B1Span3p10_0_3,cap_adv320B1Span3p10_0_4,cap_adv320B1Span3p10_0_5,cap_adv320B1Span3p10_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p10_0_0 : ReplayLeaf 39 7 := (decodeReplayLeaf 14 15588459011330574317053245444450955046579798155867381877285101189707183995325838033340889902658468293882285156772743990878396028438771062459680773799639613746948560934204808619450773426897322681744821902564089102592 (-506274473948280456219/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_1 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1356960394867370205517081934670138072272538773854400415509590822556719444722830840711691118301752878547963266680070006368092523802772731810301770605907393887432161794621221754624337409805272706373437680506597950297978771299306660224762172645527682 (-1958120870058371250843/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_2 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 726033442260768512438048705461368437527376298313714860055430634467231110978295907844966224866224000062359163495458794199012288132410700576041664117746203338135568208709955558025061210823632435915858158524550839578295357629123727024496427221803267 (-202420139211579951057/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_3 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 762544754367424010499177295174089119848221627951802590423480323143553992844461025256049109237539174958168629435256553797054824667438239478490344639317871867436406161965912904970663204831640099573057249391424640306912710014425608386339200611238018 (-2018546054924193976617/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_4 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1709606438745879732594430668637960776390499034521189110411336869545140201163316360262188042094430774535954999825379589981945403233590726526274499969099227148485996752005612734127422957640391795355319514600974798018768349915111724981211722743513344 (-246737157214029336411/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_5 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1138000304429482381582256975901086934772480409565298041290212091361757189732360663283969049838977739484772923710389212541092343214064525814058914362016473893849892331424882904938391340901796763573458086551704563321815028348118174640178047718006914 (-49684756144505354439/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_6 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 767890652610465662715562911565231849928327758879273614601717500362267543899307287656864171364886984562375176239480428003578792112352040795488391484720841827166387732785895660450014529396236393584900889268792021257771482633908647052589693011017858 (-2018583725634657246969/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_7 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1739542229072980349958598619179603064792533914268978833997524173843628601161312272102020207625622965105343917142327081542376311931233248150197514728293801633070500159859100663779992211780857056964533725634666218690745366434499886387362084545593605 (-123391959589241658243/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_8 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1467756383153416351974848249620027057941775432539435178090963519411831892867970398590200800791228124179359623349701073240637316594551839706839886823980609543376318517807013635829544594261364865466725355919790641903884811536958531670805011336913158 (-198820610097602257641/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_9 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 805845459607183043644293908518349919479525283491616010794750575086806776860175435127856687909046095338473428251254153533726965092656942209775613486948373074489206496102615661643567697690397292671881020712309284182934530657002588169826491247419654 (-1574349483502586109/390625000000000000:ℚ) true)
private def leaf_adv320B1Span3p10_0_10 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1839880869302279568823922228694446171114022889315376751162728696164587913516906156711446836565252978461685298867188251417245555227843324818290811808137022214892362594333541280995282815063694904186698603227127883489369998702171595854270192135930118 (-2042225926377224698497/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p10_0 : ChartTree 39 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p10_0_0)
          (.leaf leaf_adv320B1Span3p10_0_1))
        (.leaf leaf_adv320B1Span3p10_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p10_0_3)
          (.leaf leaf_adv320B1Span3p10_0_4))
        (.leaf leaf_adv320B1Span3p10_0_5)))
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p10_0_6)
          (.leaf leaf_adv320B1Span3p10_0_7))
        (.leaf leaf_adv320B1Span3p10_0_8))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p10_0_9)
        (.leaf leaf_adv320B1Span3p10_0_10)))

private theorem support_adv320B1Span3p10_0 : ∀ j, ((model_adv320B1Span3p10_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p10_0_0_valid : leaf_adv320B1Span3p10_0_0.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p10_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_1_valid : leaf_adv320B1Span3p10_0_1.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p10_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_2_valid : leaf_adv320B1Span3p10_0_2.Valid model_adv320B1Span3p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p10_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_3_valid : leaf_adv320B1Span3p10_0_3.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p10_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_4_valid : leaf_adv320B1Span3p10_0_4.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p10_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_5_valid : leaf_adv320B1Span3p10_0_5.Valid model_adv320B1Span3p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p10_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_6_valid : leaf_adv320B1Span3p10_0_6.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p10_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_7_valid : leaf_adv320B1Span3p10_0_7.Valid model_adv320B1Span3p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p10_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_8_valid : leaf_adv320B1Span3p10_0_8.Valid model_adv320B1Span3p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p10_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_9_valid : leaf_adv320B1Span3p10_0_9.Valid model_adv320B1Span3p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p10_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p10_0_10_valid : leaf_adv320B1Span3p10_0_10.Valid model_adv320B1Span3p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span3p10_0_10 (by decide +kernel)

private theorem valid_adv320B1Span3p10_0 : tree_adv320B1Span3p10_0.Valid model_adv320B1Span3p10_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p10_0_0_valid,leaf_adv320B1Span3p10_0_1_valid⟩,leaf_adv320B1Span3p10_0_2_valid⟩,⟨⟨leaf_adv320B1Span3p10_0_3_valid,leaf_adv320B1Span3p10_0_4_valid⟩,leaf_adv320B1Span3p10_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p10_0_6_valid,leaf_adv320B1Span3p10_0_7_valid⟩,leaf_adv320B1Span3p10_0_8_valid⟩,⟨leaf_adv320B1Span3p10_0_9_valid,leaf_adv320B1Span3p10_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p10_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p10_0.orders model_adv320B1Span3p10_0.signs := by
    simpa only [model_adv320B1Span3p10_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p10_0.orders model_adv320B1Span3p10_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p10_0.orders model_adv320B1Span3p10_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p10_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p10_0_0_valid
    · exact cap_adv320B1Span3p10_0_1_valid
    · exact cap_adv320B1Span3p10_0_2_valid
    · exact cap_adv320B1Span3p10_0_3_valid
    · exact cap_adv320B1Span3p10_0_4_valid
    · exact cap_adv320B1Span3p10_0_5_valid
    · exact cap_adv320B1Span3p10_0_6_valid
  have hExtra : model_adv320B1Span3p10_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p10_0.extra.bound := by
    simp only [model_adv320B1Span3p10_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p10_0.signs i (model_adv320B1Span3p10_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p10_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p10_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p10_0 valid_adv320B1Span3p10_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p10_0 p ha hb X h

#print axioms solution
