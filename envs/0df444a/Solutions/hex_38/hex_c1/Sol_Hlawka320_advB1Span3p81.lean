-- Prove2me | solution 1 for Hlawka320.advB1Span3p81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:01:18.087316+00:00
-- url     : https://prove2.me/submissions/1cfcb45c-d2c6-40a1-aea3-14b06dc9d364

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
private def cap_adv320B1Span3p81_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_0_valid : cap_adv320B1Span3p81_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_1_valid : cap_adv320B1Span3p81_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_2_valid : cap_adv320B1Span3p81_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_3_valid : cap_adv320B1Span3p81_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_4_valid : cap_adv320B1Span3p81_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_0_5_valid : cap_adv320B1Span3p81_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p81_0 : ChartReplay 128 52 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 86445823698567808219583795611878684244203390079525472445976554053955956434633479734730490701645079248924361973912695244108037796274319114336252607423050064757438365527640133018892788929060684073761747151700087072665698930773158946105309784642710286224106218974169597136267833792366986620790482364398507357526857831103460421891083758308981794926175488709365637391670964108777111586896878922869577757936869047731204796505539844506259644182725400180788407875362873881456681219373280565849874093565027806412777011427975188841114439069819752792250047069143174527515001745330343778020371631140041389680490144757045247353888967494309721265385417974408887377612785101044992113766437080315435299437168498621967105968603598636907422533308566089856795957165295153108085830281309105552988567433602212580504758881809364074318305009449281400902832668041112013255250058569958357220709285149249599917075250565366145071467724325889792354794188410647558762057067755443991729435902856717493875535069995369375803621485709230708473448667776812625411310060026004752052198032667382159102402310514483053757317188000558080581878810601433025336389654499202640801512922512741102491975462195864502385601311859279117519156159865231081223766349045481310835321730730628689494495876437769912527793070388687813187817888928597546518816881966960382541023597967685553466884678616329 j.val
  caps := ![cap_adv320B1Span3p81_0_0,cap_adv320B1Span3p81_0_1,cap_adv320B1Span3p81_0_2,cap_adv320B1Span3p81_0_3,cap_adv320B1Span3p81_0_4,cap_adv320B1Span3p81_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_0_0 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3543112711578678038885539933946354790257190092388285985783925136051217331261613797804718743106913827540851439346435791497573171263323977674161300122674844753996270131163520816652309319151035102766170516006692436912237116150549548883806091590467840 (-102021022723691345661/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_1 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3376843661893376788087757750697544746307111672062449470218001373490335348670155724781568710217704279472947238225171788509945102311940993357737804569295906475957826092797605912562581406736524600577422393098750171878812518545927278637583391881658624 (-972334443958293009/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_2 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3459454135500158833636722394277584100774626087197263718606821928419078922766753118674197938222168200902821261636089723469091897883468896265721567288042830975771359179037417252377781313698225503474778742290078940616853126347604596845413932770721922 (-39844857654613101/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_3 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3514217860817185654441628849231909673015078652564388253323423725958299919259366035854008915956046167756104962944625055844301112586783872052679118879782293442247062102348829797202735395773614837908542948295614095179404549982712152894885581541310723 (-126486274886787978429/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_4 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3215881622382569747864251424938488153473837596060228669475722214559948669817836488261567391463375586783653102961942249414540218901887813886299437355454412024252871206354953832595684179162448351815440865208896210834688176044211552914047048481014019 (-2893708530224405997/781250000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_5 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3537232825195446959368941669019435163225802296940339388042398123262350629742493915651693020641130168400238511313452942723928289253262173942632795508372050237162417899977182821219811476380749882374173422958678392345431620447245187244875591350190596 (-509258581636492463871/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_6 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3503219674277297261830778952658464076827788034352426805085314471953445570770731524990092054724873105898479328233428363194220455597705910914846132014611644489987985924115373345947839448880322554719883521257744110036714752055821428800207985051926785 (-10087233732682775007/2500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_7 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3462933536687553104223094906656057519512717336806496570060507499401317603135451218490204299785176795917632335115613385026530577495086348633236957305888131871544341675708165115684321517300462438572951286837064516398571597589178322990280048680185987 (-498561645846879485697/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_8 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2870638220589537256154766581383331695697085130265495086614473142541718048764001329219118982207144037915231207002740508336042038066995237696822066628134088144148846815339374117544820200600733148862006280991508201277947590482571834015496526099775749 (-254444932187371916667/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_9 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3122870556982516049431070956160803101973656132316048075330062521990193960695999093268940582154114362497878078471390512356515240649845678746114815091750724467156268189535462885425931204251900630899054416359781802436733779536983158478360258333974666 (-200280544771716982671/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_10 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3123639097739768209476984361601090121751846705267671120564837515324377667909221529324512529961903087308231675514456008401867458152302012386976917997148932973306848091040986125770836071882538366105179633897374359460514927677890732332402990272020616 (-250361909324252177193/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_0_11 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2871273948043690643591000590169360753634864528356944224116440035318113076582445766393859342769142352988040533876016873875188884202523217467971856890005062514434240159048621502270428969046840542809941914027741481716375006046909746528629271405671173 (-404556508185198590613/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_0 : ChartTree 52 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv320B1Span3p81_0_0)
            (.leaf leaf_adv320B1Span3p81_0_1))
          (.leaf leaf_adv320B1Span3p81_0_2))
        (.split 2 true
          (.leaf leaf_adv320B1Span3p81_0_3)
          (.leaf leaf_adv320B1Span3p81_0_4)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p81_0_5)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p81_0_6)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p81_0_7)
              (.leaf leaf_adv320B1Span3p81_0_8)))
          (.leaf leaf_adv320B1Span3p81_0_9))))
    (.split 2 true
      (.leaf leaf_adv320B1Span3p81_0_10)
      (.leaf leaf_adv320B1Span3p81_0_11))

private theorem support_adv320B1Span3p81_0 : ∀ j, ((model_adv320B1Span3p81_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_0_0_valid : leaf_adv320B1Span3p81_0_0.Valid model_adv320B1Span3p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p81_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_1_valid : leaf_adv320B1Span3p81_0_1.Valid model_adv320B1Span3p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p81_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_2_valid : leaf_adv320B1Span3p81_0_2.Valid model_adv320B1Span3p81_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p81_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_3_valid : leaf_adv320B1Span3p81_0_3.Valid model_adv320B1Span3p81_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_adv320B1Span3p81_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_4_valid : leaf_adv320B1Span3p81_0_4.Valid model_adv320B1Span3p81_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B1Span3p81_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_5_valid : leaf_adv320B1Span3p81_0_5.Valid model_adv320B1Span3p81_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p81_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_6_valid : leaf_adv320B1Span3p81_0_6.Valid model_adv320B1Span3p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p81_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_7_valid : leaf_adv320B1Span3p81_0_7.Valid model_adv320B1Span3p81_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p81_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_8_valid : leaf_adv320B1Span3p81_0_8.Valid model_adv320B1Span3p81_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p81_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_9_valid : leaf_adv320B1Span3p81_0_9.Valid model_adv320B1Span3p81_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p81_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_10_valid : leaf_adv320B1Span3p81_0_10.Valid model_adv320B1Span3p81_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p81_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_0_11_valid : leaf_adv320B1Span3p81_0_11.Valid model_adv320B1Span3p81_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p81_0_11 (by decide +kernel)

private theorem valid_adv320B1Span3p81_0 : tree_adv320B1Span3p81_0.Valid model_adv320B1Span3p81_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p81_0_0_valid,leaf_adv320B1Span3p81_0_1_valid⟩,leaf_adv320B1Span3p81_0_2_valid⟩,⟨leaf_adv320B1Span3p81_0_3_valid,leaf_adv320B1Span3p81_0_4_valid⟩⟩,⟨leaf_adv320B1Span3p81_0_5_valid,⟨⟨leaf_adv320B1Span3p81_0_6_valid,⟨leaf_adv320B1Span3p81_0_7_valid,leaf_adv320B1Span3p81_0_8_valid⟩⟩,leaf_adv320B1Span3p81_0_9_valid⟩⟩⟩,⟨leaf_adv320B1Span3p81_0_10_valid,leaf_adv320B1Span3p81_0_11_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p81_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_0.orders model_adv320B1Span3p81_0.signs := by
    simpa only [model_adv320B1Span3p81_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_0.orders model_adv320B1Span3p81_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_0.orders model_adv320B1Span3p81_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_0_0_valid
    · exact cap_adv320B1Span3p81_0_1_valid
    · exact cap_adv320B1Span3p81_0_2_valid
    · exact cap_adv320B1Span3p81_0_3_valid
    · exact cap_adv320B1Span3p81_0_4_valid
    · exact cap_adv320B1Span3p81_0_5_valid
  have hExtra : model_adv320B1Span3p81_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_0.extra.bound := by
    simp only [model_adv320B1Span3p81_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_0.signs i (model_adv320B1Span3p81_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_0 valid_adv320B1Span3p81_0
private def cap_adv320B1Span3p81_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_1_0_valid : cap_adv320B1Span3p81_1_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_1_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_1_1_valid : cap_adv320B1Span3p81_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_1_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_1_2_valid : cap_adv320B1Span3p81_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_1_3_valid : cap_adv320B1Span3p81_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_1_5_valid : cap_adv320B1Span3p81_1_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_1_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p81_1 : ChartReplay 128 23 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 5489388213206485773270654482200649078737022157700982354755358301945487632692656100852792991127488166460420764343857388412922551055512394842578091647215183887425322029182713939139093373265410402869466889837357372726950943793510594430717010704781361706085296519628711970019462046905992405637985679994173382620136597960002884167670758204846541076734857492449390218023310707294107414525632877613067646575780398856431140179431696940582028047728827710362467440601492483548003660048895481674451673002832440464725998291835218193732982147757563902317754352740760300007091334558366482007993264682222525782 j.val
  caps := ![cap_adv320B1Span3p81_1_0,cap_adv320B1Span3p81_1_1,cap_adv320B1Span3p81_1_2,cap_adv320B1Span3p81_1_3,cap_adv320B1Span3p81_0_4,cap_adv320B1Span3p81_1_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_1_0 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3546034109355151707388227246684602019578818137840280780997639971252291753332950108140222457470970057803544915121617195923525791661773062979065101826848031591936586571887032084711485241885645844244323433885731106781939321077835490144669452342644870 (-2042102855694109323/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_1_1 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3506748538587379084865067867028223286421924483770674517841768744392020727632934334495947860602182672237637524048311721890108550924984293988155330241225494163859441391244802254543723157940597414592228838984379678333488371535947212894911651299688704 (-40389578996170731/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_1_2 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3377058809546563126575588584253822268431051386539093575366467811238259985857288090657487693496897013149871636738122495100939643528261527500066972656725667607283105493569966162251732079856505866660920994828716318756452217619566022129130932910235776 (-972396367398918303/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_1_3 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3463709709195699608981482546453932209745429868268874523285575728467817672578569276851643865157939977902405752597709496194828190970013449203072871445844848115888989268940514303734845347140665120989906683590545438956591591482891548122818927709618432 (-1994693608115843253/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_1_4 : ReplayLeaf 23 6 := (decodeReplayLeaf 16 3370044110457036047517801504376117988420165324888210600007979918523973468359651849513231408744568398292822794176485704955951222402485801123966077299006526592957005052897661039257891809914949841239105061216849930622972398068486129019841714440736902 (-485188276164603189/125000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_1 : ChartTree 23 6 :=
  .split 2 true
    (.split 2 false
      (.split 2 true
        (.split 2 false
          (.leaf leaf_adv320B1Span3p81_1_0)
          (.leaf leaf_adv320B1Span3p81_1_1))
        (.leaf leaf_adv320B1Span3p81_1_2))
      (.leaf leaf_adv320B1Span3p81_1_3))
    (.leaf leaf_adv320B1Span3p81_1_4)

private theorem support_adv320B1Span3p81_1 : ∀ j, ((model_adv320B1Span3p81_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_1_0_valid : leaf_adv320B1Span3p81_1_0.Valid model_adv320B1Span3p81_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p81_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_1_1_valid : leaf_adv320B1Span3p81_1_1.Valid model_adv320B1Span3p81_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_1_2_valid : leaf_adv320B1Span3p81_1_2.Valid model_adv320B1Span3p81_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p81_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_1_3_valid : leaf_adv320B1Span3p81_1_3.Valid model_adv320B1Span3p81_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_1_4_valid : leaf_adv320B1Span3p81_1_4.Valid model_adv320B1Span3p81_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p81_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p81_1 : tree_adv320B1Span3p81_1.Valid model_adv320B1Span3p81_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p81_1_0_valid,leaf_adv320B1Span3p81_1_1_valid⟩,leaf_adv320B1Span3p81_1_2_valid⟩,leaf_adv320B1Span3p81_1_3_valid⟩,leaf_adv320B1Span3p81_1_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p81_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_1.orders model_adv320B1Span3p81_1.signs := by
    simpa only [model_adv320B1Span3p81_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_1.orders model_adv320B1Span3p81_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_1.orders model_adv320B1Span3p81_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_1_0_valid
    · exact cap_adv320B1Span3p81_1_1_valid
    · exact cap_adv320B1Span3p81_1_2_valid
    · exact cap_adv320B1Span3p81_1_3_valid
    · exact cap_adv320B1Span3p81_0_4_valid
    · exact cap_adv320B1Span3p81_1_5_valid
  have hExtra : model_adv320B1Span3p81_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_1.extra.bound := by
    simp only [model_adv320B1Span3p81_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_1.signs i (model_adv320B1Span3p81_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_1 valid_adv320B1Span3p81_1
private def cap_adv320B1Span3p81_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_2_1_valid : cap_adv320B1Span3p81_2_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_2_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_2_2_valid : cap_adv320B1Span3p81_2_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_2_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_2_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_2_3_valid : cap_adv320B1Span3p81_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_2_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_2_7_valid : cap_adv320B1Span3p81_2_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_2_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p81_2 : ChartReplay 128 49 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 215204084783296100068446276054669706786706121919660978982136381129266549130854525170937053211584492323308708595577416915049245789874329139100632537272754922267017684199426930847295957488747872144716995679077571265909906022697849570606274990716464074118622554116090262693399036433996408895676197887563550344851099552812897066081787809712691836469653700244200143577050019961863494217736571045171830726411285341471975773086769584618410704250487899698733278734373230695942217348046267503700349988714273641927294518755471317327990531664809311460078131489570948354058996726630209829044847510607881342454329221766612755863244316702630970050516910953387641793598126164267882894774190627324709132883047764639040239686586580273431029208917088377368875916849948633430358088048570152105211547277112654563714161035583425334395836597231270108568882402937491935147967970614765567307282479538626177366819490803397968426025567678541980190739565945097507915754104114310819148143843304110307573147299031828923697673992612801539290246862048216475983112970382721635099630782252663664515748127208253486056866761074289322504420772929123342556700609687238280826742255685265170211961973679993207548452658777600258304794776640732633214189151982959320284763733347423052089797847083758074362894614 j.val
  caps := ![cap_adv320B1Span3p81_0_0,cap_adv320B1Span3p81_2_1,cap_adv320B1Span3p81_2_2,cap_adv320B1Span3p81_2_3,cap_adv320B1Span3p81_1_2,cap_adv320B1Span3p81_1_3,cap_adv320B1Span3p81_0_4,cap_adv320B1Span3p81_2_7,cap_adv320B1Span3p81_1_5,cap_adv320B1Span3p81_1_0]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_2_0 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3547010192061627345735705114356975637408890216451621713833426890775350456908729426628339735135614008586921992849025378358214646553917809178547904442860034134249823050307168269403526410864614772749366850879047771688489480431787599642512902248943746 (-408532992414600087/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_1 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3533741077762579227913048730979796832751900395213827678519355135740281018162435809459926607495488341566935919860943568689131438825958366004842940415311040096913372563534907392127977078232572406667938727962783587741075577966750830495834804625469568 (-40700470072281153/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_2 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3541727613908766354233573063061335192340232529424494221393180217541172175385321604441864518021138071069224680770033670818698617907912416635447188884140890317772990345618176105383885453276907917597136593878765974297884125001828135261421837140865154 (-1019811408083787321/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_3 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3514593301286073933275605456035219754043409555672609827592946028385141497882481477687879988262016761590975506118016882155980837252106919563578691938230293639756274945670797688244518574143306408689157487131738826546453139996393843913349585428312192 (-126499788031371480999/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_4 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3490288440772090092456559574344358542929995768927901719235489901930104693837893338523538267859039666845633250590913865302357277559642281076141481079777150331586439515958250300690702013592389812179592097941928096170503468022008806213488359139422336 (-2009999841861730497/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_5 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3175029667302492415393398426760353611097290398127445067400659675846981845799713241715336794509589593213286974259589948851522303362104967191201629565693616268523437759123445575315819369278460434990720891354777997397063897997891565450535996504264832 (-1828447507621432629/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_6 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3229916542511076216689970693669449505129559707551056135762873443181392590324418229046957953267531339393450816474034891324571244319583266427454992047731953679825655498453790196929185345462584039769671712170312854481030534567462389933373328804753536 (-930027978652356531/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_7 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3088010516137527633007558680849937417272325322448144740220298439215866838518810800769581298881267206077913089984485235832945009253610207032659843477690582107408467366201568133033679424111824049542994312972294922588651101207914818390257659707490434 (-1778334578182108353/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_8 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3029342095337559647811491767520662925871748969616223182238672028081361561903073774438705831389158483713874996170656998607622508631859795546051821210118936104159728733636057657787234783562460908199065258920988235272553008337519468602859431803781248 (-348909678162267189579/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_9 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3455596376587561655988235608461065392500222184485262228853914092156033185300391407854454502252932351554836000848276385600590007368435961490250532625139314964791766357132185237155874466307183622449855380850048052148562794045704578674095536897286272 (-497505310132501839/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_2_10 : ReplayLeaf 49 10 := (decodeReplayLeaf 16 3451050874498847324424479951995389204276263516198303599098092386651172919609487225426955313570529853441460055170420513601230413713434668872585854380387232159670237044882853779346260817927135781053654070599831230412337702622515249319054634553753730 (-993701772323074947/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_2 : ChartTree 49 10 :=
  .split 2 true
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.split 2 false
                  (.split 2 false
                    (.split 2 true
                      (.leaf leaf_adv320B1Span3p81_2_0)
                      (.leaf leaf_adv320B1Span3p81_2_1))
                    (.leaf leaf_adv320B1Span3p81_2_2))
                  (.leaf leaf_adv320B1Span3p81_2_3))
                (.leaf leaf_adv320B1Span3p81_2_4))
              (.leaf leaf_adv320B1Span3p81_2_5))
            (.leaf leaf_adv320B1Span3p81_2_6))
          (.leaf leaf_adv320B1Span3p81_2_7))
        (.leaf leaf_adv320B1Span3p81_2_8))
      (.leaf leaf_adv320B1Span3p81_2_9))
    (.leaf leaf_adv320B1Span3p81_2_10)

private theorem support_adv320B1Span3p81_2 : ∀ j, ((model_adv320B1Span3p81_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_2_0_valid : leaf_adv320B1Span3p81_2_0.Valid model_adv320B1Span3p81_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p81_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_1_valid : leaf_adv320B1Span3p81_2_1.Valid model_adv320B1Span3p81_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p81_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_2_valid : leaf_adv320B1Span3p81_2_2.Valid model_adv320B1Span3p81_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 2 false true) leaf_adv320B1Span3p81_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_3_valid : leaf_adv320B1Span3p81_2_3.Valid model_adv320B1Span3p81_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_4_valid : leaf_adv320B1Span3p81_2_4.Valid model_adv320B1Span3p81_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p81_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_5_valid : leaf_adv320B1Span3p81_2_5.Valid model_adv320B1Span3p81_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p81_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_6_valid : leaf_adv320B1Span3p81_2_6.Valid model_adv320B1Span3p81_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p81_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_7_valid : leaf_adv320B1Span3p81_2_7.Valid model_adv320B1Span3p81_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p81_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_8_valid : leaf_adv320B1Span3p81_2_8.Valid model_adv320B1Span3p81_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p81_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_9_valid : leaf_adv320B1Span3p81_2_9.Valid model_adv320B1Span3p81_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_2_10_valid : leaf_adv320B1Span3p81_2_10.Valid model_adv320B1Span3p81_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p81_2_10 (by decide +kernel)

private theorem valid_adv320B1Span3p81_2 : tree_adv320B1Span3p81_2.Valid model_adv320B1Span3p81_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p81_2_0_valid,leaf_adv320B1Span3p81_2_1_valid⟩,leaf_adv320B1Span3p81_2_2_valid⟩,leaf_adv320B1Span3p81_2_3_valid⟩,leaf_adv320B1Span3p81_2_4_valid⟩,leaf_adv320B1Span3p81_2_5_valid⟩,leaf_adv320B1Span3p81_2_6_valid⟩,leaf_adv320B1Span3p81_2_7_valid⟩,leaf_adv320B1Span3p81_2_8_valid⟩,leaf_adv320B1Span3p81_2_9_valid⟩,leaf_adv320B1Span3p81_2_10_valid⟩

theorem middlePrimal_replay_adv320B1Span3p81_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_2.orders model_adv320B1Span3p81_2.signs := by
    simpa only [model_adv320B1Span3p81_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_2.orders model_adv320B1Span3p81_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_2.orders model_adv320B1Span3p81_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_0_0_valid
    · exact cap_adv320B1Span3p81_2_1_valid
    · exact cap_adv320B1Span3p81_2_2_valid
    · exact cap_adv320B1Span3p81_2_3_valid
    · exact cap_adv320B1Span3p81_1_2_valid
    · exact cap_adv320B1Span3p81_1_3_valid
    · exact cap_adv320B1Span3p81_0_4_valid
    · exact cap_adv320B1Span3p81_2_7_valid
    · exact cap_adv320B1Span3p81_1_5_valid
    · exact cap_adv320B1Span3p81_1_0_valid
  have hExtra : model_adv320B1Span3p81_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_2.extra.bound := by
    simp only [model_adv320B1Span3p81_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_2.signs i (model_adv320B1Span3p81_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_2 valid_adv320B1Span3p81_2

private def model_adv320B1Span3p81_3 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 104869587839078683211285426915368563346350842553860449534958870785582048988672863956525432244538510278343821364854961746035726068740912063155608537023337818 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3617829558443498508879513086845051176208022954279975041396346276779071247142492838338827699182158322426870866885844731380923299068751930579514932340900954025228262601887711404729981554752604163309659063951312170844590448981454136576793932915154945 (-204228627600341723/50000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_3 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p81_3_0

private theorem support_adv320B1Span3p81_3 : ∀ j, ((model_adv320B1Span3p81_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_3_0_valid : leaf_adv320B1Span3p81_3_0.Valid model_adv320B1Span3p81_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p81_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p81_3 : tree_adv320B1Span3p81_3.Valid model_adv320B1Span3p81_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p81_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p81_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_3.orders model_adv320B1Span3p81_3.signs := by
    simpa only [model_adv320B1Span3p81_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_3.orders model_adv320B1Span3p81_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_3.orders model_adv320B1Span3p81_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p81_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_3.extra.bound := by
    simp only [model_adv320B1Span3p81_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_3.signs i (model_adv320B1Span3p81_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_3 valid_adv320B1Span3p81_3

private def model_adv320B1Span3p81_4 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 116184179209118681931393692561678152360255600411473067252622079693834557028003004234175745733897058715832858378286193132992797390719015420074801684148630012 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_4_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3545550001088552573577489007811870018390102005733541219882652085741447067810999455093040185876172031929842427926690446871938090352407641440654828496285617668271864613866525973786042151106137327247271664226362775835897085698319507487399246100955170 (-1020912048766371669/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_4 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p81_4_0

private theorem support_adv320B1Span3p81_4 : ∀ j, ((model_adv320B1Span3p81_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_4_0_valid : leaf_adv320B1Span3p81_4_0.Valid model_adv320B1Span3p81_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p81_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p81_4 : tree_adv320B1Span3p81_4.Valid model_adv320B1Span3p81_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p81_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p81_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_4.orders model_adv320B1Span3p81_4.signs := by
    simpa only [model_adv320B1Span3p81_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_4.orders model_adv320B1Span3p81_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_4.orders model_adv320B1Span3p81_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p81_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_4.extra.bound := by
    simp only [model_adv320B1Span3p81_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_4.signs i (model_adv320B1Span3p81_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_4 valid_adv320B1Span3p81_4
private def model_adv320B1Span3p81_5 : ChartReplay 128 33 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 23834669262121869468559221435494776981228323724630780268544443911852482616999197108134066436538196006173259346060701790470642475219779697881641313777991327725722371085879623937659000464911770944583854521596657841331708027637053568249582999222964916598520740011740834510102188855660143792264343051525249018925920627637810749824624172827437716615950387162640104135343701765964602141374674644698238074411499409988893415062230094645356061234457073059934090863219998851743372977976560230877909755173262817406049880459914620781903336459409523753255786254143172511216374193946922359425108096413755662805350538411432715981254123372119741689133670452725602998317243044181268739599902205511112983991137519820702408567485470603643995377044166717558689115034894410061680042020637025049747357273214101868470896598169076795998904809525326526578966013520961677239146869 j.val
  caps := ![cap_adv320B1Span3p81_0_0,cap_adv320B1Span3p81_1_1,cap_adv320B1Span3p81_1_0,cap_adv320B1Span3p81_1_2,cap_adv320B1Span3p81_1_3,cap_adv320B1Span3p81_0_2,cap_adv320B1Span3p81_0_1,cap_adv320B1Span3p81_0_4,cap_adv320B1Span3p81_1_5,cap_adv320B1Span3p81_0_3,cap_adv320B1Span3p81_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_5_0 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3545879833380598159790851966814391057617081951314177091709696684416648185916636987999047876902457191250083320326458489448283687074765127362152568616740219733477989246527794858725576884949808153497285038963909575748542246337990773572454646115414146 (-2042013989434827141/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_1 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3512649627172752438647073309367668655077072406001586271835889658815111148346857688350833215833583114725762861614038349846512265259842087749416339430758671022403620875789543653184852075238755110699871255643600061708537666112382256377794477022429440 (-126429830440540477041/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_2 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3391835702562314708208916029664332793194558621862248977610076332716216925294145421277426347247871201522404069330670462177133056424778937452007187380443433496132986783986964136482387841648048852773560856817426343769297639591459737976737229554872576 (-390660503841819524103/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_3 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3298790541729085594483910802020044650497221344342367026017379402991233957201969941532708237009400482824884164902241813409369913022018585383024214080206608775364638479505609308763262195238254478965784273957617220316063896781471976911319997377810562 (-379943868386552750019/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_4 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3488315255485515845859977414487039930138572802357555549908209164969841380651590030928629570727224479554679535707270404814488858658583576240300281120708892229726688284536741376454718189371997729093302880404709546084594084812715187552417084170535174 (-1004431751526717297/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_5 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3482160261413065970126791203677659679400409464207756082117488128374904177386764985018979618386363396803115072871377725920643202215048075506023534024327068117825049490073808216150422499125459766787897116919052234545854817821754188572832888918843521 (-2005318939089590198253/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_6 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3431402710423632474343275966129961843788068096885486245246203827274587509622428411135957828490852547868591565082334785217585543258098938342232858071282299333302593266315201321176195578032774594684361377553777940696036964530089727837633996190433545 (-123505531424819828649/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_7 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 3356836206446727040540028153771073019258579906305951545819139340224874857999856264759865143865873476055444437819049437885229817637603902057740542202643452767691780994178089992736722017785694730387043317175277802069835970310285634625034900989317248 (-241643360520064616463/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_5_8 : ReplayLeaf 33 11 := (decodeReplayLeaf 16 2974246688396360201913954247478839814800043258939031026440735164630258991168132377014298894572454910274704160001164558824400863938603656017026325457260118181944646718931585722468453993887529809328074179121794023200323641690795102487963843395731722 (-31756111230813856593/7812500000000000000:ℚ) true)

private def tree_adv320B1Span3p81_5 : ChartTree 33 11 :=
  .split 0 false
    (.split 2 true
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv320B1Span3p81_5_0)
              (.leaf leaf_adv320B1Span3p81_5_1))
            (.leaf leaf_adv320B1Span3p81_5_2))
          (.leaf leaf_adv320B1Span3p81_5_3))
        (.leaf leaf_adv320B1Span3p81_5_4))
      (.leaf leaf_adv320B1Span3p81_5_5))
    (.split 2 false
      (.leaf leaf_adv320B1Span3p81_5_6)
      (.split 0 true
        (.leaf leaf_adv320B1Span3p81_5_7)
        (.leaf leaf_adv320B1Span3p81_5_8)))

private theorem support_adv320B1Span3p81_5 : ∀ j, ((model_adv320B1Span3p81_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_5_0_valid : leaf_adv320B1Span3p81_5_0.Valid model_adv320B1Span3p81_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p81_5_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_1_valid : leaf_adv320B1Span3p81_5_1.Valid model_adv320B1Span3p81_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_5_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_2_valid : leaf_adv320B1Span3p81_5_2.Valid model_adv320B1Span3p81_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p81_5_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_3_valid : leaf_adv320B1Span3p81_5_3.Valid model_adv320B1Span3p81_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span3p81_5_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_4_valid : leaf_adv320B1Span3p81_5_4.Valid model_adv320B1Span3p81_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_5_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_5_valid : leaf_adv320B1Span3p81_5_5.Valid model_adv320B1Span3p81_5 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span3p81_5_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_6_valid : leaf_adv320B1Span3p81_5_6.Valid model_adv320B1Span3p81_5 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p81_5_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_7_valid : leaf_adv320B1Span3p81_5_7.Valid model_adv320B1Span3p81_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B1Span3p81_5_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_5_8_valid : leaf_adv320B1Span3p81_5_8.Valid model_adv320B1Span3p81_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B1Span3p81_5_8 (by decide +kernel)

private theorem valid_adv320B1Span3p81_5 : tree_adv320B1Span3p81_5.Valid model_adv320B1Span3p81_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p81_5_0_valid,leaf_adv320B1Span3p81_5_1_valid⟩,leaf_adv320B1Span3p81_5_2_valid⟩,leaf_adv320B1Span3p81_5_3_valid⟩,leaf_adv320B1Span3p81_5_4_valid⟩,leaf_adv320B1Span3p81_5_5_valid⟩,⟨leaf_adv320B1Span3p81_5_6_valid,⟨leaf_adv320B1Span3p81_5_7_valid,leaf_adv320B1Span3p81_5_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p81_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_5.orders model_adv320B1Span3p81_5.signs := by
    simpa only [model_adv320B1Span3p81_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_5.orders model_adv320B1Span3p81_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_5.orders model_adv320B1Span3p81_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_0_0_valid
    · exact cap_adv320B1Span3p81_1_1_valid
    · exact cap_adv320B1Span3p81_1_0_valid
    · exact cap_adv320B1Span3p81_1_2_valid
    · exact cap_adv320B1Span3p81_1_3_valid
    · exact cap_adv320B1Span3p81_0_2_valid
    · exact cap_adv320B1Span3p81_0_1_valid
    · exact cap_adv320B1Span3p81_0_4_valid
    · exact cap_adv320B1Span3p81_1_5_valid
    · exact cap_adv320B1Span3p81_0_3_valid
    · exact cap_adv320B1Span3p81_0_5_valid
  have hExtra : model_adv320B1Span3p81_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_5.extra.bound := by
    simp only [model_adv320B1Span3p81_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_5.signs i (model_adv320B1Span3p81_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_5 valid_adv320B1Span3p81_5
private def cap_adv320B1Span3p81_6_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_4_valid : cap_adv320B1Span3p81_6_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_6_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_5_valid : cap_adv320B1Span3p81_6_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_6_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_8_valid : cap_adv320B1Span3p81_6_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_6_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_9_valid : cap_adv320B1Span3p81_6_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_6_11 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_11_valid : cap_adv320B1Span3p81_6_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_11) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p81_6_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p81_6_12_valid : cap_adv320B1Span3p81_6_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p81_6_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p81_6 : ChartReplay 128 75 19 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1766178116681407882101087779968004215183413613289400610273100105938508370254629209532219978094264855800103871906504686157641771612843230104555411884463830069012833483148000933574268436958767537328894804889478257516911365900453879532305629447062571978361740415614429647705392473364952797666920401499267557298773654245441306983785626723448552142677691433442826008844647109587524975159306072186915334295934572762115530248310544915643514130200609032337473006054934675247169700258465031461008781795224532815486436312090427005206762151244003367264654182233344942393213175070528226504803453673409089853911903102805159038721691609169612252558938342848717918348221664561949645603771596019725544684918305803685449411458914271707537609442965296831161447669906632759636612316611309905157929356202963160884202383955308617342681049441718958299667171029348696177641722115093560046446967111125507013724218851087920190394822249179358621813655333766161256788629033462034210954366539647861241494571243022018286399640328286610236165902385795832564104413246721137600598842301205004281859722305323510729717261364019498040715243985620867256724063509108059268753124237585472569710264328852730914994995057364176926908782442975720072691626228624937693649901467788746879309534432096649397578185117659553372245746203674845803251580539727799124632115203631266077802568972232551689415912119773432509072554026301491596037448857391738283443712784155692399763732735793460835943964531182992095882810214554483081004692025261151070377730013289778021252701654708505955158129964468015779368201982033449747313492227367647497508763272652553461724983998434912940216449399159453978901693653268653261754205224326759830524800105451757928759106644265078423229786194278177842622287905854112247112769515299374547376375643687539973571844854143027600372149346140229289291242095763463431220080748602078514871149701781197993150083253519619091068762469803690797421935854593997888491802582413200 j.val
  caps := ![cap_adv320B1Span3p81_2_1,cap_adv320B1Span3p81_1_1,cap_adv320B1Span3p81_2_2,cap_adv320B1Span3p81_2_3,cap_adv320B1Span3p81_6_4,cap_adv320B1Span3p81_6_5,cap_adv320B1Span3p81_1_2,cap_adv320B1Span3p81_1_3,cap_adv320B1Span3p81_6_8,cap_adv320B1Span3p81_6_9,cap_adv320B1Span3p81_0_0,cap_adv320B1Span3p81_6_11,cap_adv320B1Span3p81_6_12,cap_adv320B1Span3p81_0_4,cap_adv320B1Span3p81_1_5,cap_adv320B1Span3p81_2_7,cap_adv320B1Span3p81_1_0,cap_adv320B1Span3p81_0_1,cap_adv320B1Span3p81_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_6_0 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3547403370490784690135931695276094058470083764623255412907175825918552781913353549306334949028094465780084784128744926401169800697480680404238874530487059140959866927753231595287872141435084267741262603449676455133473936780603171416192859592950016 (-102144569885932661259/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_1 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3518392037852168731432733936832500195544401539325970588421264506415827263753931627946093671767376698716019941132921206237181850602882002620365234435431977313659167338167053577519468569426305008035527837834102894660533275818173147651667560485355650 (-506546058188988423/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_2 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3520312373914975366110404249990653051888411412668760733704068347338157979265493076265910614526359986552023849126808493944697957558280105730031009517665908403396842163065063252794740239646032138421651937708975472193606520278345715437914499155144832 (-506822536895677131/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_3 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3544324466920265176486902521347225319831090906333377371440102489013933687274696121984266472554840030060647407145183972903431976509307820218696313408399536888838941942205671380904457270365054392530647733381295539296129250725763300083934433475002625 (-510279575904388296723/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_4 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3538951037070756647154158752183039782363727536565587687615668537537349813113165724274216415878545768345937508180247471815220979584234848669628196815531388287848392073822113434786415580100272308677387810557640500492750450375806774498116577953808641 (-203802383666158608957/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_5 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3363540191691840340204898978277031504787425182037571559310977882324986339714561866737930731140226158617233136126189474186757254068623713388558736281329862080051902507587609501020217203958967386699120947341256159417205496451964699236046666619572481 (-387401517358017645843/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_6 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3206053464000201135862798431316083632865637866247517577898652092189084311475364137817112225455294290534866534322736729809082626458898672626419203916951010873361281161844224453718270675025396501511578314575124359487580757191245950416039454293094657 (-369262718339775448359/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_7 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3426942069237348969635954958068791971126477041846690767876235431953203129784564880871915246778810169182821598719979721020574576411321441164030541993024951003177426283626226377948407351523964912500672276764688039975977457713365833914994285131415682 (-39470394070526589/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_8 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3527363903365470781745779335381452199845967539782025404173985495123050696366071266671954796872099856912200413833768752509979759160677218208115148312191644376612358897976715404473445083395997033805097305694814089128277827632809775835573681834393865 (-406270204595158781217/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_9 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3453455292781322533473576556332628436894722043495040819390045903839522259283837844600631516582791613019962294724260725913944575114686227750418993758132420891043795086210643158001011342857628824180385426907832054513889824712276892914504595396407424 (-397757649632305491/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_10 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3511785337895752688498703315902835178560888482338438561757034390168685790662874997738458267605784806751446764600139081955376618640184114103204865416516491276019887857209450411260024272897913212032300223941253403036000855749166767308755083647484170 (-40447590887218671/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_11 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3204686729416912089776720327846447213736956760462293599240464766916879391577220845620037986097588043941457050328028136552018831601084680851369119187198801179777284121245130932465854671957837479479602960952630907245519546285090552794757217945518210 (-1845526500571177353/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_12 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3010767507632968614133174302722101020093522520049836242322680141828552084868451329772899071078411637887582678955559979954007759900168642788189918368684206643964029473981917899207725592203904530607596112281722004181314459634553209516260976845705346 (-216731450957163129/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_13 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3318720116850914544966663718433648173081349267316191800481057630617084674838458360395764585958630630086540938831557730750808756940494580680387493396489231804726929300053235800815458656186940494114415586423260206722524030571562810131659402495242368 (-1911196458791297397/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_14 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3501050720254483224742022876391006557424609724671970673567557435686659833009824077688878521158202443765887912279344219965043782343327157134543232781826275302535098504166963677200037420315586312740948878022330911715318552938701111751220269074841871 (-2016197652932991747/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_15 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3455961528518555322335770736008233886486357449727953628971650851221821123734365059919826078445510162915814066468255061962860440839740961307414849732017356440364055006871610267807665369952805875822015140298346583282975201679653522536072726583980162 (-995115760061608431/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_16 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3518492162256386344595063041437126285374040481742082061025797843712029336043809677855980340088235965890248333020772335797576007607781542632712434886349078368355587862421967155772102696761019801213295371501628486111512176305415158459838410545922321 (-2026241924588982027/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_6_17 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3359752993916346562721923184521523452268825977208143075120821191508021069792131376957272791798600719101873398773311825194569029264689778606628881840190837012911596542348581184162196841829263071650585730857667748250468867792309140634033725256450176 (-1934826615719862309/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_6 : ChartTree 75 19 :=
  .split 2 true
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 0 true
                      (.split 1 true
                        (.split 1 false
                          (.split 2 true
                            (.split 2 false
                              (.split 0 false
                                (.split 0 true
                                  (.leaf leaf_adv320B1Span3p81_6_0)
                                  (.leaf leaf_adv320B1Span3p81_6_1))
                                (.leaf leaf_adv320B1Span3p81_6_2))
                              (.leaf leaf_adv320B1Span3p81_6_3))
                            (.leaf leaf_adv320B1Span3p81_6_4))
                          (.leaf leaf_adv320B1Span3p81_6_5))
                        (.leaf leaf_adv320B1Span3p81_6_6))
                      (.leaf leaf_adv320B1Span3p81_6_7))
                    (.leaf leaf_adv320B1Span3p81_6_8))
                  (.leaf leaf_adv320B1Span3p81_6_9))
                (.leaf leaf_adv320B1Span3p81_6_10))
              (.leaf leaf_adv320B1Span3p81_6_11))
            (.leaf leaf_adv320B1Span3p81_6_12))
          (.leaf leaf_adv320B1Span3p81_6_13))
        (.leaf leaf_adv320B1Span3p81_6_14))
      (.leaf leaf_adv320B1Span3p81_6_15))
    (.split 0 false
      (.leaf leaf_adv320B1Span3p81_6_16)
      (.leaf leaf_adv320B1Span3p81_6_17))

private theorem support_adv320B1Span3p81_6 : ∀ j, ((model_adv320B1Span3p81_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_6_0_valid : leaf_adv320B1Span3p81_6_0.Valid model_adv320B1Span3p81_6 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p81_6_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_1_valid : leaf_adv320B1Span3p81_6_1.Valid model_adv320B1Span3p81_6 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p81_6_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_2_valid : leaf_adv320B1Span3p81_6_2.Valid model_adv320B1Span3p81_6 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p81_6_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_3_valid : leaf_adv320B1Span3p81_6_3.Valid model_adv320B1Span3p81_6 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p81_6_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_4_valid : leaf_adv320B1Span3p81_6_4.Valid model_adv320B1Span3p81_6 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p81_6_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_5_valid : leaf_adv320B1Span3p81_6_5.Valid model_adv320B1Span3p81_6 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p81_6_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_6_valid : leaf_adv320B1Span3p81_6_6.Valid model_adv320B1Span3p81_6 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p81_6_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_7_valid : leaf_adv320B1Span3p81_6_7.Valid model_adv320B1Span3p81_6 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span3p81_6_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_8_valid : leaf_adv320B1Span3p81_6_8.Valid model_adv320B1Span3p81_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span3p81_6_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_9_valid : leaf_adv320B1Span3p81_6_9.Valid model_adv320B1Span3p81_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p81_6_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_10_valid : leaf_adv320B1Span3p81_6_10.Valid model_adv320B1Span3p81_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p81_6_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_11_valid : leaf_adv320B1Span3p81_6_11.Valid model_adv320B1Span3p81_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p81_6_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_12_valid : leaf_adv320B1Span3p81_6_12.Valid model_adv320B1Span3p81_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p81_6_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_13_valid : leaf_adv320B1Span3p81_6_13.Valid model_adv320B1Span3p81_6 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p81_6_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_14_valid : leaf_adv320B1Span3p81_6_14.Valid model_adv320B1Span3p81_6 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span3p81_6_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_15_valid : leaf_adv320B1Span3p81_6_15.Valid model_adv320B1Span3p81_6 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p81_6_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_16_valid : leaf_adv320B1Span3p81_6_16.Valid model_adv320B1Span3p81_6 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p81_6_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_6_17_valid : leaf_adv320B1Span3p81_6_17.Valid model_adv320B1Span3p81_6 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p81_6_17 (by decide +kernel)

private theorem valid_adv320B1Span3p81_6 : tree_adv320B1Span3p81_6.Valid model_adv320B1Span3p81_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p81_6_0_valid,leaf_adv320B1Span3p81_6_1_valid⟩,leaf_adv320B1Span3p81_6_2_valid⟩,leaf_adv320B1Span3p81_6_3_valid⟩,leaf_adv320B1Span3p81_6_4_valid⟩,leaf_adv320B1Span3p81_6_5_valid⟩,leaf_adv320B1Span3p81_6_6_valid⟩,leaf_adv320B1Span3p81_6_7_valid⟩,leaf_adv320B1Span3p81_6_8_valid⟩,leaf_adv320B1Span3p81_6_9_valid⟩,leaf_adv320B1Span3p81_6_10_valid⟩,leaf_adv320B1Span3p81_6_11_valid⟩,leaf_adv320B1Span3p81_6_12_valid⟩,leaf_adv320B1Span3p81_6_13_valid⟩,leaf_adv320B1Span3p81_6_14_valid⟩,leaf_adv320B1Span3p81_6_15_valid⟩,⟨leaf_adv320B1Span3p81_6_16_valid,leaf_adv320B1Span3p81_6_17_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p81_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_6.orders model_adv320B1Span3p81_6.signs := by
    simpa only [model_adv320B1Span3p81_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_6.orders model_adv320B1Span3p81_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_6.orders model_adv320B1Span3p81_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_2_1_valid
    · exact cap_adv320B1Span3p81_1_1_valid
    · exact cap_adv320B1Span3p81_2_2_valid
    · exact cap_adv320B1Span3p81_2_3_valid
    · exact cap_adv320B1Span3p81_6_4_valid
    · exact cap_adv320B1Span3p81_6_5_valid
    · exact cap_adv320B1Span3p81_1_2_valid
    · exact cap_adv320B1Span3p81_1_3_valid
    · exact cap_adv320B1Span3p81_6_8_valid
    · exact cap_adv320B1Span3p81_6_9_valid
    · exact cap_adv320B1Span3p81_0_0_valid
    · exact cap_adv320B1Span3p81_6_11_valid
    · exact cap_adv320B1Span3p81_6_12_valid
    · exact cap_adv320B1Span3p81_0_4_valid
    · exact cap_adv320B1Span3p81_1_5_valid
    · exact cap_adv320B1Span3p81_2_7_valid
    · exact cap_adv320B1Span3p81_1_0_valid
    · exact cap_adv320B1Span3p81_0_1_valid
    · exact cap_adv320B1Span3p81_0_3_valid
  have hExtra : model_adv320B1Span3p81_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_6.extra.bound := by
    simp only [model_adv320B1Span3p81_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_6.signs i (model_adv320B1Span3p81_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_6 valid_adv320B1Span3p81_6

private def model_adv320B1Span3p81_7 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 43947638612868491198035777865715381452818389696031937264186582762197142954715991163685648496263149088968627292332509555069422198717688735529721310950718208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_7_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3546149028416393759682123338370784102601119111173411157199728741718058918445194878936444791691655935391007005194343460444976174944464543238705897507060956015731839919612165274431835922762072316305136035239551434382249002991604877068111474789003298 (-2042169049680638829/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_7 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p81_7_0

private theorem support_adv320B1Span3p81_7 : ∀ j, ((model_adv320B1Span3p81_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_7_0_valid : leaf_adv320B1Span3p81_7_0.Valid model_adv320B1Span3p81_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p81_7_0 (by decide +kernel)

private theorem valid_adv320B1Span3p81_7 : tree_adv320B1Span3p81_7.Valid model_adv320B1Span3p81_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p81_7_0_valid

theorem middlePrimal_replay_adv320B1Span3p81_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_7.orders model_adv320B1Span3p81_7.signs := by
    simpa only [model_adv320B1Span3p81_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_7.orders model_adv320B1Span3p81_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_7.orders model_adv320B1Span3p81_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p81_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_7.extra.bound := by
    simp only [model_adv320B1Span3p81_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_7.signs i (model_adv320B1Span3p81_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_7 valid_adv320B1Span3p81_7
private def model_adv320B1Span3p81_8 : ChartReplay 128 14 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 55339601851703958764995602359233742296989765844228830704283105575596784805641809683013297635618811070154683702581288487739352880178730464599217055395701745001576838255516941458616903153345073977703676320372908953859208944320698938724434431333004826119705906897371222137313126492463342807067063938311019103881067162095369266010948340625820771639463586538435946020 j.val
  caps := ![cap_adv320B1Span3p81_0_0,cap_adv320B1Span3p81_0_2,cap_adv320B1Span3p81_1_0,cap_adv320B1Span3p81_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p81_8_0 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3546377564192307552681581474036769059161357292648372965198083250522660001753393486412407928033952318248995434065921684872804746930822763722552272498123573919795950327809181171190193223362616459664404200366171057720097997302604718506105469338353920 (-408460134403629357/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_8_1 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3293433104695443232947239807288654926992531674823515124112923944103406629578067048420043942599666568861658019731411147688427907957807528175411706709371707282042355088294256898589430787239658535037667722052919237358709386125120307440073996409139330 (-948317061586132797/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p81_8_2 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3387698303794438628699304051663831878458974636320148811368165942111648024364679526540170910680149533484379308841353124032511337590059732178727987384875363372612391379916674824405299107548086195695522265128120707948697881491136606380971176924041344 (-390183976480425807/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p81_8 : ChartTree 14 4 :=
  .split 0 false
    (.split 0 true
      (.leaf leaf_adv320B1Span3p81_8_0)
      (.leaf leaf_adv320B1Span3p81_8_1))
    (.leaf leaf_adv320B1Span3p81_8_2)

private theorem support_adv320B1Span3p81_8 : ∀ j, ((model_adv320B1Span3p81_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p81_8_0_valid : leaf_adv320B1Span3p81_8_0.Valid model_adv320B1Span3p81_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p81_8_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_8_1_valid : leaf_adv320B1Span3p81_8_1.Valid model_adv320B1Span3p81_8 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_8) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p81_8_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p81_8_2_valid : leaf_adv320B1Span3p81_8_2.Valid model_adv320B1Span3p81_8 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p81_8) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv320B1Span3p81_8_2 (by decide +kernel)

private theorem valid_adv320B1Span3p81_8 : tree_adv320B1Span3p81_8.Valid model_adv320B1Span3p81_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p81_8_0_valid,leaf_adv320B1Span3p81_8_1_valid⟩,leaf_adv320B1Span3p81_8_2_valid⟩

theorem middlePrimal_replay_adv320B1Span3p81_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p81_8.orders model_adv320B1Span3p81_8.signs := by
    simpa only [model_adv320B1Span3p81_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p81_8.orders model_adv320B1Span3p81_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p81_8.orders model_adv320B1Span3p81_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p81_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p81_0_0_valid
    · exact cap_adv320B1Span3p81_0_2_valid
    · exact cap_adv320B1Span3p81_1_0_valid
    · exact cap_adv320B1Span3p81_0_3_valid
  have hExtra : model_adv320B1Span3p81_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p81_8.extra.bound := by
    simp only [model_adv320B1Span3p81_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p81_8.signs i (model_adv320B1Span3p81_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p81_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p81_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p81_8 valid_adv320B1Span3p81_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p81_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p81_8 p ha hb X h

#print axioms solution
