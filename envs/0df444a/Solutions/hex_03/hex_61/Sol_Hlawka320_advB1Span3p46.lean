-- Prove2me | solution 1 for Hlawka320.advB1Span3p46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:45:43.400482+00:00
-- url     : https://prove2.me/submissions/7f47471e-1266-499f-8215-04e4693d8079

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
private def cap_adv320B1Span3p46_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_0_valid : cap_adv320B1Span3p46_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p46_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_1_valid : cap_adv320B1Span3p46_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p46_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_2_valid : cap_adv320B1Span3p46_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p46_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_3_valid : cap_adv320B1Span3p46_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p46_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_4_valid : cap_adv320B1Span3p46_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p46_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p46_0_5_valid : cap_adv320B1Span3p46_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p46_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p46_0 : ChartReplay 128 46 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 279523463339370437025984428695827669621421802123040229130011249493808566791214509146050509184525226931355256851463155580615923290459363584902941163023227567611643650800616125755935830993534481187390802850190075149570289639993595865970219901220054986657215636013401344659058426558853376808093604790466676914598348450093909677841653004692834126933131915243795633698954881036690611102280181940868612311777908579238174272680045351949553399915998057168142862072064800443111363655981787489563423934494860254874727543829734809078581272815312470258271916462607081279699672061710417628026645083240440838391179762940308472031148510186848591671040409692374372468243276814223609695957390081215586114073344686449013385421092739835077158436425418008130630124428390645465123070537169663488071243228076750755019309278826057022918338328389531003243854578693909165515783954500262185407570952172037375476814526565425580424325580591182647209073419702327304419118471154075469772539214860955824286723952779208154391100011417402422850482583399238292895322233747304924190744678198884972821515927780754810689664194220228847076595429105431207312873388113558118299948270558241384546814965489807078226474631190774973635 j.val
  caps := ![cap_adv320B1Span3p46_0_0,cap_adv320B1Span3p46_0_1,cap_adv320B1Span3p46_0_2,cap_adv320B1Span3p46_0_3,cap_adv320B1Span3p46_0_4,cap_adv320B1Span3p46_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p46_0_0 : ReplayLeaf 46 6 := (decodeReplayLeaf 11 2012773559031789784920071359540508975976608006480451935889603042527792798013066629124323346517415460299001882905631061022924635089310603218685728942129992715156974698752 (-2033754648347261292927/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_1 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 3087753667347204997157236171159353207906659420224284869268071710327049885808848486159041157788160797210151798567228486759946432437907187290915683063059762352850265159213010057629468703934584196719826715380792976319098043609872266194875366049546496 (-1992217374264103163529/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_2 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2871126522412088640328261252578232037250284127090906423075071923807323423052999379743371330962687345744849325307982918290619808583681426499800841401069042877807469305024728655084008072938262346788067669739115593833885283862285804353146825511522434 (-1959850237229568582771/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_3 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2891026534266803972174097875019821044200398049587081081887998377899896145289409914730775591701974293970383494832826812982097606247129920653279112172004084285672799656439838468660652477926729723508713507538868811040052236934608746496302654486347905 (-49019793167753334723/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_4 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2664542318855488507944893584099192695162994268791671692006223817453624368563031810694250361871881017738543033677523828412491577758592661096764342176198634502692287793917014646509574442952511639462793026579497212143032816877005581210541027155812610 (-40236632478750147/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_5 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2885740231402755311237984525855873621096534483172795089463581050797404464551781976179969665020834602832826180868710738222958308462749901318269435782447142343615962302364614872987137994529646552351150836946401672070044044285838207268640319131058436 (-15741690866759429187/4000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_6 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2891513794212099339759161105462717876816234876727672101505839030386909444018194625771786862415126248593693167025445097086630978360155186190023721832451299154116604184644148603552269275829995738002950247305383672509337575652060974134549863965560963 (-196280202452965005381/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_7 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2368816477836688653421828800460072110904145439644472084064187921804523790354533967391916075421865102965014977932218752938922957336614357690776737575257773003365655454919331334316699909644138068424752660096084592840318228711620348444996451856068868 (-2010417470485502570169/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_8 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2586503159846416116360041761065143864064071241578166481714985764305493575881444114542725864012695853038994878149006562213796436448808230175945816198572853217954942189036491351439391567091765953628140580560070881628290226800917765171931176679735552 (-1019318492537994844017/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_9 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 1946354291185279379524208785390462893870799624177536814669994371191250344028959232936634701019800357464227091927454235894667539982151079351158625394706352217481126187429651793009176214785677455568197301129513421326857975219548321401069076979114114 (-24830618162334093831/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_10 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 2101021751118379932567725352591593478551212293808488456629433561725622069811072608027296196054529408942297787406239597871134048276495806670238402599444278022600669657311979107778178371166427946024766043586109878927380790950322864424643645329867010 (-2502988003146657/625000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_0_11 : ReplayLeaf 46 6 := (decodeReplayLeaf 16 1809282783651019809810714687801641429551804082824064515779865019520942474786871409105971042415236599689911481574321319135886369046930248316893985346470679735958008248821210198120672624638251528794698938574883956943708808866558751149776674104770820 (-811528413472424811/200000000000000000:ℚ) true)

private def tree_adv320B1Span3p46_0 : ChartTree 46 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p46_0_0)
          (.leaf leaf_adv320B1Span3p46_0_1))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p46_0_2)
          (.leaf leaf_adv320B1Span3p46_0_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B1Span3p46_0_4)
          (.leaf leaf_adv320B1Span3p46_0_5))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p46_0_6)
          (.leaf leaf_adv320B1Span3p46_0_7))))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv320B1Span3p46_0_8)
        (.leaf leaf_adv320B1Span3p46_0_9))
      (.split 0 true
        (.leaf leaf_adv320B1Span3p46_0_10)
        (.leaf leaf_adv320B1Span3p46_0_11)))

private theorem support_adv320B1Span3p46_0 : ∀ j, ((model_adv320B1Span3p46_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p46_0_0_valid : leaf_adv320B1Span3p46_0_0.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p46_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_1_valid : leaf_adv320B1Span3p46_0_1.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p46_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_2_valid : leaf_adv320B1Span3p46_0_2.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p46_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_3_valid : leaf_adv320B1Span3p46_0_3.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p46_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_4_valid : leaf_adv320B1Span3p46_0_4.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p46_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_5_valid : leaf_adv320B1Span3p46_0_5.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p46_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_6_valid : leaf_adv320B1Span3p46_0_6.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B1Span3p46_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_7_valid : leaf_adv320B1Span3p46_0_7.Valid model_adv320B1Span3p46_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p46_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_8_valid : leaf_adv320B1Span3p46_0_8.Valid model_adv320B1Span3p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p46_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_9_valid : leaf_adv320B1Span3p46_0_9.Valid model_adv320B1Span3p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p46_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_10_valid : leaf_adv320B1Span3p46_0_10.Valid model_adv320B1Span3p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p46_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_0_11_valid : leaf_adv320B1Span3p46_0_11.Valid model_adv320B1Span3p46_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p46_0_11 (by decide +kernel)

private theorem valid_adv320B1Span3p46_0 : tree_adv320B1Span3p46_0.Valid model_adv320B1Span3p46_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p46_0_0_valid,leaf_adv320B1Span3p46_0_1_valid⟩,⟨leaf_adv320B1Span3p46_0_2_valid,leaf_adv320B1Span3p46_0_3_valid⟩⟩,⟨⟨leaf_adv320B1Span3p46_0_4_valid,leaf_adv320B1Span3p46_0_5_valid⟩,⟨leaf_adv320B1Span3p46_0_6_valid,leaf_adv320B1Span3p46_0_7_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p46_0_8_valid,leaf_adv320B1Span3p46_0_9_valid⟩,⟨leaf_adv320B1Span3p46_0_10_valid,leaf_adv320B1Span3p46_0_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p46_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p46_0.orders model_adv320B1Span3p46_0.signs := by
    simpa only [model_adv320B1Span3p46_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p46_0.orders model_adv320B1Span3p46_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p46_0.orders model_adv320B1Span3p46_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p46_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p46_0_0_valid
    · exact cap_adv320B1Span3p46_0_1_valid
    · exact cap_adv320B1Span3p46_0_2_valid
    · exact cap_adv320B1Span3p46_0_3_valid
    · exact cap_adv320B1Span3p46_0_4_valid
    · exact cap_adv320B1Span3p46_0_5_valid
  have hExtra : model_adv320B1Span3p46_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p46_0.extra.bound := by
    simp only [model_adv320B1Span3p46_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p46_0.signs i (model_adv320B1Span3p46_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p46_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p46_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p46_0 valid_adv320B1Span3p46_0
private def model_adv320B1Span3p46_1 : ChartReplay 128 48 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1656939520198291158457964476888504126080126046064120367662508482015028276313182302647636654500215593732724496731629221499748914496027186441905461989186413642309342993652811756153976334212731151773357459410979047782030187659563919192468652014959314365450424833981985757303084608206697042667133479875225865791221563123179845226475108528304438657351288703715782004682518869261033399920224444448608254083355742422277418210390830877862584824385991523814324444770134931779315657740782221016293655947645114768419369067614312460341252736946099950015700899233230394416725930364238731780558232078078863001936484077478487968188896042421740167851975461638156726055378639178394927763122153748038288724765038687093146299157112900775406920225589713127051041422116350991064932872899443481047116974204953818163817882790037937098804578804302716938994886586447490671397325103528990791474646734229858139802164222312856769039770606184494521572357996559893038239686356484384419367906124964483726094292227717475573959196757411061094628131937409638616185954583519709918060688713832017591322774540651354150332353482813160950662139504768050203888203477520528063257826711290356282299220365327152086314932011140701156327894993747634424008045573892678181646096971388029423 j.val
  caps := ![cap_adv320B1Span3p46_0_0,cap_adv320B1Span3p46_0_1,cap_adv320B1Span3p46_0_2,cap_adv320B1Span3p46_0_3,cap_adv320B1Span3p46_0_4,cap_adv320B1Span3p46_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p46_1_0 : ReplayLeaf 48 6 := (decodeReplayLeaf 13 9490818351355932311960838413036836895713334939946164253437921429423332726518069480285228936023283733081791321021806517026038233096878026441979198786898424852702666651195665637808828484984526831059200 (-1016625729776932065093/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_1 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 3083352595492983811516212918003883832392441853128855846747143021095954868369558233084759467380963804992503095755886587453826354507163395705223544462191993085700459589497949753823370210610217693064475454504229323725185725034672456728898897264738560 (-995892916171229637303/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_2 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2870598446925322431045904484453190845210982725661813092089396483883956610430715428524008363128652378450564497842745716806938520885134051162733608702715457585165666465831072582676405654949125313021550016306472190203570201768455935627799294906253442 (-48994741268589670263/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_3 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2896710808195381676392140158580100373098998375813989151719485859959077301866249075439233299292918307172344298027236108554500643439686610037411010677227241998585208438074996701920126701179475772878441581980178892781438046080146412012571639979552897 (-1960688564103278133/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_4 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2676626271729886860367534476339063362414859948941888933042456475805005774476801461084334313052071545457701739785987357787561485611683114268912150712520645957869888855022041885128410293048816577470489699133830626294896342866849568834513752928780546 (-2011550373805797794217/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_5 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2883978651386700016739807768661023399584602156795641985570424639989841276788100824892764075893573014114101831148481390983112801427800270525616176035086298609771084750483550463440603945664344052008965913271478013910966616684673687274666123126341892 (-1966599082317040838061/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_6 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2891831879338092806211555521388587488204508400905120732536618256766380195455211935440687316253762628516781880597860845859581646194857130465290806090584882294901874298835347198978831195502903334907117615342104032924905473362882183047096643300843651 (-1962814903327102333029/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_7 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2361747601129894689159035361705570842871736567898835925550192875218847238633565772664963226715533217228274069750961573405337009626750831170042248846411743781366791016389555721270358943446849439610811871848914120070913285293989674890002433537118468 (-10050482266124151/2500000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_8 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2594984535594932713323920693342143337144542917640370803977108064155734335747162187047314488353512670174207174173486772458237748164584959331449032998373545751600945064701719210400625241343518396058875991667408093417873128583994963476960222654988544 (-2039617168515427371/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_9 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 1949454423004872169827877501462431080792591522174767223544534076828856740509910158644201861087758601980433259995703937304882327660760613407525483556157371212235624374474286921864283984852437347441512667340917821403504670866292441337161769536237698 (-198668622124542292959/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_10 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 2052649578104582112588141632495173723228035770139417706078638815639695157787493596229802398111620661925456122531736220071072568195145116973629447427941881495634755568212749967716755242657118495577896998990491642245383852532886333839056843546263810 (-2000947284718677845697/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p46_1_11 : ReplayLeaf 48 6 := (decodeReplayLeaf 16 1807513259320894318089817419168720437251998501989791729417154120792557781464624506054664460222276491730614497082851629124084168420215263938139176500155538355134841556637410055089712350592305833173351809222434365727149487525618536353805116289286404 (-203243368801039744179/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p46_1 : ChartTree 48 6 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p46_1_0)
          (.leaf leaf_adv320B1Span3p46_1_1))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p46_1_2)
          (.leaf leaf_adv320B1Span3p46_1_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B1Span3p46_1_4)
          (.leaf leaf_adv320B1Span3p46_1_5))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p46_1_6)
          (.leaf leaf_adv320B1Span3p46_1_7))))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv320B1Span3p46_1_8)
        (.leaf leaf_adv320B1Span3p46_1_9))
      (.split 0 true
        (.leaf leaf_adv320B1Span3p46_1_10)
        (.leaf leaf_adv320B1Span3p46_1_11)))

private theorem support_adv320B1Span3p46_1 : ∀ j, ((model_adv320B1Span3p46_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p46_1_0_valid : leaf_adv320B1Span3p46_1_0.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p46_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_1_valid : leaf_adv320B1Span3p46_1_1.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p46_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_2_valid : leaf_adv320B1Span3p46_1_2.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p46_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_3_valid : leaf_adv320B1Span3p46_1_3.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p46_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_4_valid : leaf_adv320B1Span3p46_1_4.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p46_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_5_valid : leaf_adv320B1Span3p46_1_5.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p46_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_6_valid : leaf_adv320B1Span3p46_1_6.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv320B1Span3p46_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_7_valid : leaf_adv320B1Span3p46_1_7.Valid model_adv320B1Span3p46_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p46_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_8_valid : leaf_adv320B1Span3p46_1_8.Valid model_adv320B1Span3p46_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p46_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_9_valid : leaf_adv320B1Span3p46_1_9.Valid model_adv320B1Span3p46_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p46_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_10_valid : leaf_adv320B1Span3p46_1_10.Valid model_adv320B1Span3p46_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p46_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p46_1_11_valid : leaf_adv320B1Span3p46_1_11.Valid model_adv320B1Span3p46_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p46_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p46_1_11 (by decide +kernel)

private theorem valid_adv320B1Span3p46_1 : tree_adv320B1Span3p46_1.Valid model_adv320B1Span3p46_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p46_1_0_valid,leaf_adv320B1Span3p46_1_1_valid⟩,⟨leaf_adv320B1Span3p46_1_2_valid,leaf_adv320B1Span3p46_1_3_valid⟩⟩,⟨⟨leaf_adv320B1Span3p46_1_4_valid,leaf_adv320B1Span3p46_1_5_valid⟩,⟨leaf_adv320B1Span3p46_1_6_valid,leaf_adv320B1Span3p46_1_7_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p46_1_8_valid,leaf_adv320B1Span3p46_1_9_valid⟩,⟨leaf_adv320B1Span3p46_1_10_valid,leaf_adv320B1Span3p46_1_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p46_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p46_1.orders model_adv320B1Span3p46_1.signs := by
    simpa only [model_adv320B1Span3p46_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p46_1.orders model_adv320B1Span3p46_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p46_1.orders model_adv320B1Span3p46_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p46_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p46_0_0_valid
    · exact cap_adv320B1Span3p46_0_1_valid
    · exact cap_adv320B1Span3p46_0_2_valid
    · exact cap_adv320B1Span3p46_0_3_valid
    · exact cap_adv320B1Span3p46_0_4_valid
    · exact cap_adv320B1Span3p46_0_5_valid
  have hExtra : model_adv320B1Span3p46_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p46_1.extra.bound := by
    simp only [model_adv320B1Span3p46_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p46_1.signs i (model_adv320B1Span3p46_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p46_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p46_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p46_1 valid_adv320B1Span3p46_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p46_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p46_1 p ha hb X h

#print axioms solution
