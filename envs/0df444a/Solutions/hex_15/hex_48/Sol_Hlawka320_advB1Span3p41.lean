-- Prove2me | solution 1 for Hlawka320.advB1Span3p41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:19:55.069932+00:00
-- url     : https://prove2.me/submissions/7f1f5dd0-4d31-4446-a328-f2f16f0f845b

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

private def model_adv320B1Span3p41_0 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 127421299510975236144220663473267098083153382831906651931961092473347225275319711992355590229811868445934169442470952544436285485844320132290702462438494135 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_0_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3405805948160207972798643490781946656187699575540937625639069256492365519808496479048885673000946562271498060192098657304579420835949238994307078243334684577089807742845298852649125374570928175657665121980004323826768701363803404059643081389199394 (-1961347784237104390863/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_0 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p41_0_0

private theorem support_adv320B1Span3p41_0 : ∀ j, ((model_adv320B1Span3p41_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_0_0_valid : leaf_adv320B1Span3p41_0_0.Valid model_adv320B1Span3p41_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_0_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_0 : tree_adv320B1Span3p41_0.Valid model_adv320B1Span3p41_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_0_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_0.orders model_adv320B1Span3p41_0.signs := by
    simpa only [model_adv320B1Span3p41_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_0.orders model_adv320B1Span3p41_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_0.orders model_adv320B1Span3p41_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_0.extra.bound := by
    simp only [model_adv320B1Span3p41_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_0.signs i (model_adv320B1Span3p41_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_0 valid_adv320B1Span3p41_0
private def cap_adv320B1Span3p41_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_1_0_valid : cap_adv320B1Span3p41_1_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_1_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_1_1_valid : cap_adv320B1Span3p41_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_1_2_valid : cap_adv320B1Span3p41_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_1_3_valid : cap_adv320B1Span3p41_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p41_1 : ChartReplay 128 20 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 19332141952776941715378007320239211378039526993971296423421386024507685094511813055535232807386854268821653609920840954361152820892290005703621941136812379548212159986612321983558346714817164724779564353998943874302598505168558606504012618452798902014671785652234769835938575159890520047673370398347000065983267587619473779071190322455398498080839777322303692828738761061621744420654126034982472763703243179417622097911321738663432991062823068269346167939063771732001368511496874059417428355383671267783387516085276592 j.val
  caps := ![cap_adv320B1Span3p41_1_0,cap_adv320B1Span3p41_1_1,cap_adv320B1Span3p41_1_2,cap_adv320B1Span3p41_1_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_1_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3405892736535561152256328470080129143887144769791349232865974645766508978361271162225703438380524138516340275220784621470781193233043163264711060383300195957538454894392035520539824359926918979164157006679799276098512400277735076876541913326526593 (-1961397765001414053/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_1_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2789529482811379315328574741642977719563769018350940460354035382019251241498010987570546204664888460080915102472932174018547291986166329912024841534258595105471810366899453869343703134607192094170468275015655211029942308594778393606356999934435457 (-970257788003644641/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_1_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3326084808557374349499911361727724205657499939761993990496640370682492860179558293368083376744022179180169857918978990385817038087212741455467337423483660208674308705678115638448873392461385792777962860916260735064241252352657393370691312749105281 (-963808632036654737823/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_1_3 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3300281546221982690499554013474391377999816217357482982303970871739833868990902288901077065522114490403879676279105627118368089652884156518945536173303306044678820010697861296830656690037322086037910570379296776203120299273454961112021492388286593 (-190057801851098613/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_1_4 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 2321833882564999573094869398487914380952022204070276788613907136387782000219553068297910285323740913493813390180041990725550352808688968176221099444046322694473429097066277960542880883418178352084774559080672301946269531063210958558220630471413889 (-1020504563651756838057/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_1 : ChartTree 20 4 :=
  .split 2 false
    (.leaf leaf_adv320B1Span3p41_1_0)
    (.split 2 true
      (.leaf leaf_adv320B1Span3p41_1_1)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p41_1_2)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p41_1_3)
          (.leaf leaf_adv320B1Span3p41_1_4))))

private theorem support_adv320B1Span3p41_1 : ∀ j, ((model_adv320B1Span3p41_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_1_0_valid : leaf_adv320B1Span3p41_1_0.Valid model_adv320B1Span3p41_1 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B1Span3p41_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_1_1_valid : leaf_adv320B1Span3p41_1_1.Valid model_adv320B1Span3p41_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p41_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_1_2_valid : leaf_adv320B1Span3p41_1_2.Valid model_adv320B1Span3p41_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p41_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_1_3_valid : leaf_adv320B1Span3p41_1_3.Valid model_adv320B1Span3p41_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p41_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_1_4_valid : leaf_adv320B1Span3p41_1_4.Valid model_adv320B1Span3p41_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span3p41_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p41_1 : tree_adv320B1Span3p41_1.Valid model_adv320B1Span3p41_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p41_1_0_valid,⟨leaf_adv320B1Span3p41_1_1_valid,⟨leaf_adv320B1Span3p41_1_2_valid,⟨leaf_adv320B1Span3p41_1_3_valid,leaf_adv320B1Span3p41_1_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p41_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_1.orders model_adv320B1Span3p41_1.signs := by
    simpa only [model_adv320B1Span3p41_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_1.orders model_adv320B1Span3p41_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_1.orders model_adv320B1Span3p41_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p41_1_0_valid
    · exact cap_adv320B1Span3p41_1_1_valid
    · exact cap_adv320B1Span3p41_1_2_valid
    · exact cap_adv320B1Span3p41_1_3_valid
  have hExtra : model_adv320B1Span3p41_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_1.extra.bound := by
    simp only [model_adv320B1Span3p41_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_1.signs i (model_adv320B1Span3p41_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_1 valid_adv320B1Span3p41_1

private def model_adv320B1Span3p41_2 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 217050014631095265176474307408081558385759056347110897406130777434661555737072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3370427885943965865158534490589761901037211205074785562284563858831244543250674799871055728627746109288372482146670320926311004881770968708939398296596325750541023286322189591513448598066403822358489780441727948594360819803227167159010411833983010 (-245847155387188461579/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_2 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p41_2_0

private theorem support_adv320B1Span3p41_2 : ∀ j, ((model_adv320B1Span3p41_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_2_0_valid : leaf_adv320B1Span3p41_2_0.Valid model_adv320B1Span3p41_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_2 : tree_adv320B1Span3p41_2.Valid model_adv320B1Span3p41_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_2.orders model_adv320B1Span3p41_2.signs := by
    simpa only [model_adv320B1Span3p41_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_2.orders model_adv320B1Span3p41_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_2.orders model_adv320B1Span3p41_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_2.extra.bound := by
    simp only [model_adv320B1Span3p41_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_2.signs i (model_adv320B1Span3p41_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_2 valid_adv320B1Span3p41_2

private def model_adv320B1Span3p41_3 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1903597895690690222126374600941834033523714295238887693671024530785289161398041413740497827217389193616310597594050490438589880191 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_3_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3525755687681371913490035298231211140968289273061954177636377812351109945419098531123186769274954165189996464328683789951862806014716408606368959805536730864444477444358307139418795070085168937613900924630884026128838025686337314014276228795154466 (-1020033410581059487209/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_3 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p41_3_0

private theorem support_adv320B1Span3p41_3 : ∀ j, ((model_adv320B1Span3p41_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_3_0_valid : leaf_adv320B1Span3p41_3_0.Valid model_adv320B1Span3p41_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_3 : tree_adv320B1Span3p41_3.Valid model_adv320B1Span3p41_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_3.orders model_adv320B1Span3p41_3.signs := by
    simpa only [model_adv320B1Span3p41_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_3.orders model_adv320B1Span3p41_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_3.orders model_adv320B1Span3p41_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_3.extra.bound := by
    simp only [model_adv320B1Span3p41_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_3.signs i (model_adv320B1Span3p41_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_3 valid_adv320B1Span3p41_3
private def cap_adv320B1Span3p41_4_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_4_4_valid : cap_adv320B1Span3p41_4_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_4_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_4_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_4_5_valid : cap_adv320B1Span3p41_4_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_4_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_4_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_4_6_valid : cap_adv320B1Span3p41_4_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_4_6) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_4_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_4_7_valid : cap_adv320B1Span3p41_4_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_4_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p41_4 : ChartReplay 128 32 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1753078476221443462805221443801458870138502104341153950151970522267086755334595772288677931930046689129360014619373876412652563079198472369808584908473393852031092548705795181931362303562723762278032837461845897885964314022477937158328268215733066071676885787924865677700410068966387692716512770406065687863819968586492403237597401251736416514877546664943884925534083023764466069660299925838207852574144090176348599733771781472037037089834806538175831214040165058300839078207801491422882633373305137577348158106777783815594245911662025744983108009748214680161804194138821246812864881672419208404123576862450900234445790077001803778261062234425193525327288703204022463577974428384958426407861825683834055175619426934409525031759622289501390607708433144124476061191890491935886940044665564769253851850209293912234810447399327744521 j.val
  caps := ![cap_adv320B1Span3p41_1_0,cap_adv320B1Span3p41_1_1,cap_adv320B1Span3p41_1_2,cap_adv320B1Span3p41_1_3,cap_adv320B1Span3p41_4_4,cap_adv320B1Span3p41_4_5,cap_adv320B1Span3p41_4_6,cap_adv320B1Span3p41_4_7]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_4_0 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3426209994184026605567026732262701638664951053181229351021303921130429689449194534541215552317036591253244338417481663865138994022077388624166112490083646319742598852732547187394585261181482744390207014468689999702754308631570466343579926390452353 (-1973098117110822603/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_1 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3468312228017200499462704998591279103998090603779611926318643761216708467614600708632864571880759802276596367011154542640717508417920569962068696864974624250175272283777264908049406584834670043124955215432582940618293122702827063987047128978550914 (-402717234196696167/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_2 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3352975712606334302257024791496218334502325446165108509162814686755418730802586517217187756004053436683890672253761910045466485689220964639183212177682064869321705197420579244250952835646033025356149706018442397017560632342640327756900680347074689 (-19598131619578971897/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_3 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3341417386807152839194052322205297646741164168708754957189317732387601807317913347471530848783751091138039557063175334216730512936588965656333275670008425189951167896625709385288330766036096923992896041777060685811622281090283694175021728043294850 (-76970697928896226899/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_4 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 2382239008561556137074356090619202508769633473005235406721756709255763635483576320885855314976380809183210942190068506297083673513168234853822103439392991838779701474029629765881786546357211070674123649761037612465847026202810694281889838501474433 (-2003922788047639258359/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_5 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 2732473184735217006533120895606163362513034903693791525354069543832301848496877557213640337805458047146686267497640376513546345849380365719771021462287188576463600903700391694291069169025296466904908708138051460145187462551400594986919093730848897 (-1996648358110440992703/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_6 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 3197418307168827884197820951277742497540584365964809338097129481790443809373752329376268362263641941168511000599919486065766223433424653926771819115161140976039216380498021897258553331180995403941658060737332450988854322720448612248196310706053249 (-1990406930419209460611/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_7 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 2004420428790983633711343508436966269800215122453653158920063628745960760645765049326834504185942942978323569980629778254314147576412219273230461297594120962479953026194134238455085733441498475995817922264086329544906650660745607258914294909067394 (-253017765057451151247/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_4_8 : ReplayLeaf 32 8 := (decodeReplayLeaf 16 2115171329838813069574616691866607718779188359975646347839225957814028816142548708780952485677028248161260380063331970856933369968569594369572841994311231158551933433055897054186454708988852372644850733531521169608874834176633857693403787068567681 (-391235317351581897177/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_4 : ChartTree 32 8 :=
  .split 2 false
    (.leaf leaf_adv320B1Span3p41_4_0)
    (.split 2 true
      (.leaf leaf_adv320B1Span3p41_4_1)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p41_4_2)
        (.split 1 true
          (.leaf leaf_adv320B1Span3p41_4_3)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B1Span3p41_4_4)
              (.split 2 false
                (.leaf leaf_adv320B1Span3p41_4_5)
                (.split 1 false
                  (.leaf leaf_adv320B1Span3p41_4_6)
                  (.leaf leaf_adv320B1Span3p41_4_7))))
            (.leaf leaf_adv320B1Span3p41_4_8)))))

private theorem support_adv320B1Span3p41_4 : ∀ j, ((model_adv320B1Span3p41_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_4_0_valid : leaf_adv320B1Span3p41_4_0.Valid model_adv320B1Span3p41_4 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B1Span3p41_4_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_1_valid : leaf_adv320B1Span3p41_4_1.Valid model_adv320B1Span3p41_4 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p41_4_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_2_valid : leaf_adv320B1Span3p41_4_2.Valid model_adv320B1Span3p41_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B1Span3p41_4_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_3_valid : leaf_adv320B1Span3p41_4_3.Valid model_adv320B1Span3p41_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p41_4_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_4_valid : leaf_adv320B1Span3p41_4_4.Valid model_adv320B1Span3p41_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p41_4_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_5_valid : leaf_adv320B1Span3p41_4_5.Valid model_adv320B1Span3p41_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p41_4_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_6_valid : leaf_adv320B1Span3p41_4_6.Valid model_adv320B1Span3p41_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p41_4_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_7_valid : leaf_adv320B1Span3p41_4_7.Valid model_adv320B1Span3p41_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_adv320B1Span3p41_4_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_4_8_valid : leaf_adv320B1Span3p41_4_8.Valid model_adv320B1Span3p41_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p41_4_8 (by decide +kernel)

private theorem valid_adv320B1Span3p41_4 : tree_adv320B1Span3p41_4.Valid model_adv320B1Span3p41_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B1Span3p41_4_0_valid,⟨leaf_adv320B1Span3p41_4_1_valid,⟨leaf_adv320B1Span3p41_4_2_valid,⟨leaf_adv320B1Span3p41_4_3_valid,⟨⟨leaf_adv320B1Span3p41_4_4_valid,⟨leaf_adv320B1Span3p41_4_5_valid,⟨leaf_adv320B1Span3p41_4_6_valid,leaf_adv320B1Span3p41_4_7_valid⟩⟩⟩,leaf_adv320B1Span3p41_4_8_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p41_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_4.orders model_adv320B1Span3p41_4.signs := by
    simpa only [model_adv320B1Span3p41_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_4.orders model_adv320B1Span3p41_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_4.orders model_adv320B1Span3p41_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p41_1_0_valid
    · exact cap_adv320B1Span3p41_1_1_valid
    · exact cap_adv320B1Span3p41_1_2_valid
    · exact cap_adv320B1Span3p41_1_3_valid
    · exact cap_adv320B1Span3p41_4_4_valid
    · exact cap_adv320B1Span3p41_4_5_valid
    · exact cap_adv320B1Span3p41_4_6_valid
    · exact cap_adv320B1Span3p41_4_7_valid
  have hExtra : model_adv320B1Span3p41_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_4.extra.bound := by
    simp only [model_adv320B1Span3p41_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_4.signs i (model_adv320B1Span3p41_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_4 valid_adv320B1Span3p41_4

private def model_adv320B1Span3p41_5 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1608005346393373420436449686695914750555679744867886089867141111563822324633546962812201582667774722735180472805664726635571224220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_5_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3403369414011343490019070817508656751657501544368327550210724975290972967791132183177398273316385270348301725255105617987333478382102561061363585889457002084345612567501427148515136831730027659941850869030682660044804855277065528270442800560517154 (-391988924258463451737/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_5 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p41_5_0

private theorem support_adv320B1Span3p41_5 : ∀ j, ((model_adv320B1Span3p41_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_5_0_valid : leaf_adv320B1Span3p41_5_0.Valid model_adv320B1Span3p41_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_5 : tree_adv320B1Span3p41_5.Valid model_adv320B1Span3p41_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_5.orders model_adv320B1Span3p41_5.signs := by
    simpa only [model_adv320B1Span3p41_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_5.orders model_adv320B1Span3p41_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_5.orders model_adv320B1Span3p41_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_5.extra.bound := by
    simp only [model_adv320B1Span3p41_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_5.signs i (model_adv320B1Span3p41_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_5 valid_adv320B1Span3p41_5

private def model_adv320B1Span3p41_6 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1589557288524520795963956785433374907617462394402831298843762421521878253295916288721191337295739818119417427110042480405631377052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_6_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3382120639955991218548803191560049407685414959330505083956984434913948670322647359975538183850199041189926368736033627351536147808952155555253892683578103627882116757029909150353548599262714269530200058611330009994452395224608516508000113440923682 (-973853900900968073481/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_6 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p41_6_0

private theorem support_adv320B1Span3p41_6 : ∀ j, ((model_adv320B1Span3p41_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_6_0_valid : leaf_adv320B1Span3p41_6_0.Valid model_adv320B1Span3p41_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_6_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_6 : tree_adv320B1Span3p41_6.Valid model_adv320B1Span3p41_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_6_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_6.orders model_adv320B1Span3p41_6.signs := by
    simpa only [model_adv320B1Span3p41_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_6.orders model_adv320B1Span3p41_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_6.orders model_adv320B1Span3p41_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_6.extra.bound := by
    simp only [model_adv320B1Span3p41_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_6.signs i (model_adv320B1Span3p41_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_6 valid_adv320B1Span3p41_6

private def model_adv320B1Span3p41_7 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2104560200699208891264997768139919703046252998587243855601925087819964809763708155419929274854531376262557451544732257432179227250276505372514159606139949057474295138992340138171768427648121717432887523777570713072673006398226499043431014340980736 (-229945087208078955837/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_7 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p41_7_0

private theorem support_adv320B1Span3p41_7 : ∀ j, ((model_adv320B1Span3p41_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_7_0_valid : leaf_adv320B1Span3p41_7_0.Valid model_adv320B1Span3p41_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_7_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_7 : tree_adv320B1Span3p41_7.Valid model_adv320B1Span3p41_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_7_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_7.orders model_adv320B1Span3p41_7.signs := by
    simpa only [model_adv320B1Span3p41_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_7.orders model_adv320B1Span3p41_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_7.orders model_adv320B1Span3p41_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_7.extra.bound := by
    simp only [model_adv320B1Span3p41_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_7.signs i (model_adv320B1Span3p41_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_7 valid_adv320B1Span3p41_7

private def model_adv320B1Span3p41_8 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 307127284571230731227366906519636375098040778992015084909997579045604765618881310995554223311308788497023556005915902692766567269376830031962039240581036147231124704430880665055510010897750560074840798789573605044775988661198651392 (-1737871308589935591/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_8 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p41_8_0

private theorem support_adv320B1Span3p41_8 : ∀ j, ((model_adv320B1Span3p41_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_8_0_valid : leaf_adv320B1Span3p41_8_0.Valid model_adv320B1Span3p41_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_8_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_8 : tree_adv320B1Span3p41_8.Valid model_adv320B1Span3p41_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_8_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_8.orders model_adv320B1Span3p41_8.signs := by
    simpa only [model_adv320B1Span3p41_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_8.orders model_adv320B1Span3p41_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_8.orders model_adv320B1Span3p41_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_8.extra.bound := by
    simp only [model_adv320B1Span3p41_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_8.signs i (model_adv320B1Span3p41_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_8 valid_adv320B1Span3p41_8

private def model_adv320B1Span3p41_9 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2317382523976779502908426757231372830890100901636028 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 5959785883308128173983847910478979815430106527763778135709211874645084738898866970910709813905438799426430943346877720990951278295586749810466755721532774163980618689769764105310969856 (-15866535803397431133/3906250000000000000:ℚ) true)

private def tree_adv320B1Span3p41_9 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_9_0

private theorem support_adv320B1Span3p41_9 : ∀ j, ((model_adv320B1Span3p41_9.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_9_0_valid : leaf_adv320B1Span3p41_9_0.Valid model_adv320B1Span3p41_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_9_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_9 : tree_adv320B1Span3p41_9.Valid model_adv320B1Span3p41_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_9_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_9 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_9.orders model_adv320B1Span3p41_9.signs := by
    simpa only [model_adv320B1Span3p41_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_9.orders model_adv320B1Span3p41_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_9.orders model_adv320B1Span3p41_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_9.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_9.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_9.extra.bound := by
    simp only [model_adv320B1Span3p41_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_9.signs i (model_adv320B1Span3p41_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_9 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_9 valid_adv320B1Span3p41_9

private def model_adv320B1Span3p41_10 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 488974960849018127546703952492875402188234746295665810818992110328135783472493055001009630060335423317867725468483722009241618515819990440093415151985570971950602235579533768108179015839988662200958785878752983541041194760053284864 (-2027715947432275354083/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_10 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p41_10_0

private theorem support_adv320B1Span3p41_10 : ∀ j, ((model_adv320B1Span3p41_10.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_10_0_valid : leaf_adv320B1Span3p41_10_0.Valid model_adv320B1Span3p41_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_10_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_10 : tree_adv320B1Span3p41_10.Valid model_adv320B1Span3p41_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_10_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_10 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_10.orders model_adv320B1Span3p41_10.signs := by
    simpa only [model_adv320B1Span3p41_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_10.orders model_adv320B1Span3p41_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_10.orders model_adv320B1Span3p41_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_10.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_10.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_10.extra.bound := by
    simp only [model_adv320B1Span3p41_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_10.signs i (model_adv320B1Span3p41_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_10 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_10 valid_adv320B1Span3p41_10

private def model_adv320B1Span3p41_11 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1078526906936552482871500456351724526266176000491077762718870822366821269007585777306322707510385509337490423446043585082098299144 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_11_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 679284800526720546963659119055759174719408407478031949615851480598035247399609365793865211525833582759343301812439937719758598420271904063677723040154741372153576286904471131692190973076832073537614827030138055033824651537563113434680867564703744 (-2041014195534609162987/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_11 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p41_11_0

private theorem support_adv320B1Span3p41_11 : ∀ j, ((model_adv320B1Span3p41_11.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_11_0_valid : leaf_adv320B1Span3p41_11_0.Valid model_adv320B1Span3p41_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_11_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_11 : tree_adv320B1Span3p41_11.Valid model_adv320B1Span3p41_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_11_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_11 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_11.orders model_adv320B1Span3p41_11.signs := by
    simpa only [model_adv320B1Span3p41_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_11.orders model_adv320B1Span3p41_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_11.orders model_adv320B1Span3p41_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_11.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_11.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_11.extra.bound := by
    simp only [model_adv320B1Span3p41_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_11.signs i (model_adv320B1Span3p41_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_11 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_11 valid_adv320B1Span3p41_11

private def model_adv320B1Span3p41_12 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3555256073425420010451222102063145540240489159200564533597349211097163573789147318901822928906730252367120675902849758644348118548711880455012681898711017423728991737123820149896015872 (-1749059534575052103/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_12 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p41_12_0

private theorem support_adv320B1Span3p41_12 : ∀ j, ((model_adv320B1Span3p41_12.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_12_0_valid : leaf_adv320B1Span3p41_12_0.Valid model_adv320B1Span3p41_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_12_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_12 : tree_adv320B1Span3p41_12.Valid model_adv320B1Span3p41_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_12_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_12 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_12.orders model_adv320B1Span3p41_12.signs := by
    simpa only [model_adv320B1Span3p41_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_12.orders model_adv320B1Span3p41_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_12.orders model_adv320B1Span3p41_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_12.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_12.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_12.extra.bound := by
    simp only [model_adv320B1Span3p41_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_12.signs i (model_adv320B1Span3p41_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_12 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_12 valid_adv320B1Span3p41_12

private def model_adv320B1Span3p41_13 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_13_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29555657428210965563258664083984912898612260849037208319628224006925354739892500000556601034331136700888099234828913154367959721848777517189469811209451006019658591697892799119144114372201051288920064 (-1923458356077152103/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_13 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p41_13_0

private theorem support_adv320B1Span3p41_13 : ∀ j, ((model_adv320B1Span3p41_13.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_13_0_valid : leaf_adv320B1Span3p41_13_0.Valid model_adv320B1Span3p41_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_13_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_13 : tree_adv320B1Span3p41_13.Valid model_adv320B1Span3p41_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_13_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_13 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_13.orders model_adv320B1Span3p41_13.signs := by
    simpa only [model_adv320B1Span3p41_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_13.orders model_adv320B1Span3p41_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_13.orders model_adv320B1Span3p41_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_13.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_13.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_13.extra.bound := by
    simp only [model_adv320B1Span3p41_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_13.signs i (model_adv320B1Span3p41_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_13 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_13 valid_adv320B1Span3p41_13

private def model_adv320B1Span3p41_14 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 735205265367966255075730912023092717750747733726680537601765112588076676225843482464446709584457796576900795550985498729676987574328559190256678410452110761148259319729638840657650381192334738632153615472310007492980952442810744866 (-476697746004565567623/125000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_14 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_14_0

private theorem support_adv320B1Span3p41_14 : ∀ j, ((model_adv320B1Span3p41_14.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_14_0_valid : leaf_adv320B1Span3p41_14_0.Valid model_adv320B1Span3p41_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_14_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_14 : tree_adv320B1Span3p41_14.Valid model_adv320B1Span3p41_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_14_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_14 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_14.orders model_adv320B1Span3p41_14.signs := by
    simpa only [model_adv320B1Span3p41_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_14.orders model_adv320B1Span3p41_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_14.orders model_adv320B1Span3p41_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_14.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_14.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_14.extra.bound := by
    simp only [model_adv320B1Span3p41_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_14.signs i (model_adv320B1Span3p41_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_14 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_14 valid_adv320B1Span3p41_14

private def model_adv320B1Span3p41_15 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 715325676128129591336879472482471500098555177372188526356561897911400702231152857606105641410061608814993679994366409424211043529954101218874207724009333821418265533609533500175765179721540236249454938951881337828863139688681332770 (-185523227130715270329/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_15 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_15_0

private theorem support_adv320B1Span3p41_15 : ∀ j, ((model_adv320B1Span3p41_15.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_15_0_valid : leaf_adv320B1Span3p41_15_0.Valid model_adv320B1Span3p41_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_15_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_15 : tree_adv320B1Span3p41_15.Valid model_adv320B1Span3p41_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_15_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_15 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_15.orders model_adv320B1Span3p41_15.signs := by
    simpa only [model_adv320B1Span3p41_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_15.orders model_adv320B1Span3p41_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_15.orders model_adv320B1Span3p41_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_15.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_15.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_15.extra.bound := by
    simp only [model_adv320B1Span3p41_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_15.signs i (model_adv320B1Span3p41_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_15 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_15 valid_adv320B1Span3p41_15

private def model_adv320B1Span3p41_16 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172334591606585677577473411004985210023851523547731724603460324769458551931496 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2343594009977173216753530776740650887537707928098629437395068359720159652274765128251895095000812314939234679139699164144826467698514158988916607098469896004822882390056530575118525203210600486650057513792195194238524921577119497344027674361810944 (-63352557010983560403/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_16 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p41_16_0

private theorem support_adv320B1Span3p41_16 : ∀ j, ((model_adv320B1Span3p41_16.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_16_0_valid : leaf_adv320B1Span3p41_16_0.Valid model_adv320B1Span3p41_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_16_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_16 : tree_adv320B1Span3p41_16.Valid model_adv320B1Span3p41_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_16_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_16 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_16.orders model_adv320B1Span3p41_16.signs := by
    simpa only [model_adv320B1Span3p41_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_16.orders model_adv320B1Span3p41_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_16.orders model_adv320B1Span3p41_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_16.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_16.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_16.extra.bound := by
    simp only [model_adv320B1Span3p41_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_16.signs i (model_adv320B1Span3p41_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_16 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_16 valid_adv320B1Span3p41_16

private def model_adv320B1Span3p41_17 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_17_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 136204375635657815529458079834412256414517092433873366102330525020564066720552551631745906793689169845140148556888222197401600365388243532058274358157468330798505435812159258929991302528570731949814413286473683660800 (-1006310490490311357/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_17 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_17_0

private theorem support_adv320B1Span3p41_17 : ∀ j, ((model_adv320B1Span3p41_17.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_17_0_valid : leaf_adv320B1Span3p41_17_0.Valid model_adv320B1Span3p41_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_17_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_17 : tree_adv320B1Span3p41_17.Valid model_adv320B1Span3p41_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_17_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_17 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_17.orders model_adv320B1Span3p41_17.signs := by
    simpa only [model_adv320B1Span3p41_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_17.orders model_adv320B1Span3p41_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_17.orders model_adv320B1Span3p41_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_17.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_17.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_17.extra.bound := by
    simp only [model_adv320B1Span3p41_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_17.signs i (model_adv320B1Span3p41_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_17 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_17 valid_adv320B1Span3p41_17

private def model_adv320B1Span3p41_18 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 172543659820760938057467350608686188810135356900613398590123042947038869510592 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_18_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2890888225061183260084554531933198818755482211216045954273901550941667193821265073965875770265405826077366045698454536095900194156818145765473480780212596889173478304340255588143569449833355846625313219063630944435136126370204942773901830704971810 (-1965133012936127709/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_18 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p41_18_0

private theorem support_adv320B1Span3p41_18 : ∀ j, ((model_adv320B1Span3p41_18.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_18_0_valid : leaf_adv320B1Span3p41_18_0.Valid model_adv320B1Span3p41_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_18_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_18 : tree_adv320B1Span3p41_18.Valid model_adv320B1Span3p41_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_18_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_18 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_18.orders model_adv320B1Span3p41_18.signs := by
    simpa only [model_adv320B1Span3p41_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_18.orders model_adv320B1Span3p41_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_18.orders model_adv320B1Span3p41_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_18.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_18.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_18.extra.bound := by
    simp only [model_adv320B1Span3p41_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_18.signs i (model_adv320B1Span3p41_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_18 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_18 valid_adv320B1Span3p41_18

private def model_adv320B1Span3p41_19 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 810817162246566086585224346762279124226160277316122575719877293534006641669903271007023386084470864487515450530587795050432077024 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_19_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2487119816872352507986095778989023132227103057536668745030121239085978378458054362497236541270485734430558874169186442455325727082947558451820350110052904841730439091640785263061473247560425038466992849419808533172919401573525028026418508445192192 (-2032589235141635338209/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_19 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p41_19_0

private theorem support_adv320B1Span3p41_19 : ∀ j, ((model_adv320B1Span3p41_19.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_19_0_valid : leaf_adv320B1Span3p41_19_0.Valid model_adv320B1Span3p41_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_19_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_19 : tree_adv320B1Span3p41_19.Valid model_adv320B1Span3p41_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_19_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_19 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_19.orders model_adv320B1Span3p41_19.signs := by
    simpa only [model_adv320B1Span3p41_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_19.orders model_adv320B1Span3p41_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_19.orders model_adv320B1Span3p41_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_19.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_19.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_19.extra.bound := by
    simp only [model_adv320B1Span3p41_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_19.signs i (model_adv320B1Span3p41_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_19 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_19 valid_adv320B1Span3p41_19

private def model_adv320B1Span3p41_20 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 712904316495813699719775109000962465428094832227069822429208866773185573162344960510711047231973572810989377787087721040212236410287999805789584258407681605840471057396172116490204882919710635086292656683955486260845190819823357986 (-1848952394272950374727/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_20 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_20_0

private theorem support_adv320B1Span3p41_20 : ∀ j, ((model_adv320B1Span3p41_20.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_20_0_valid : leaf_adv320B1Span3p41_20_0.Valid model_adv320B1Span3p41_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_20_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_20 : tree_adv320B1Span3p41_20.Valid model_adv320B1Span3p41_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_20_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_20 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_20.orders model_adv320B1Span3p41_20.signs := by
    simpa only [model_adv320B1Span3p41_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_20.orders model_adv320B1Span3p41_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_20.orders model_adv320B1Span3p41_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_20.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_20.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_20.extra.bound := by
    simp only [model_adv320B1Span3p41_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_20.signs i (model_adv320B1Span3p41_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_20 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_20 valid_adv320B1Span3p41_20

private def model_adv320B1Span3p41_21 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_21_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 743275101145193954736398479953132321940973654748236611288894095530695090424999791695355420836482716154341186472508245086928390341560008201577999881796880985059875103490191834989968469826185158985806549926564340689518441423902748706 (-1927720529119569654303/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_21 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_21_0

private theorem support_adv320B1Span3p41_21 : ∀ j, ((model_adv320B1Span3p41_21.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_21_0_valid : leaf_adv320B1Span3p41_21_0.Valid model_adv320B1Span3p41_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_21_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_21 : tree_adv320B1Span3p41_21.Valid model_adv320B1Span3p41_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_21_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_21 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_21.orders model_adv320B1Span3p41_21.signs := by
    simpa only [model_adv320B1Span3p41_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_21.orders model_adv320B1Span3p41_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_21.orders model_adv320B1Span3p41_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_21.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_21.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_21.extra.bound := by
    simp only [model_adv320B1Span3p41_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_21.signs i (model_adv320B1Span3p41_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_21 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_21 valid_adv320B1Span3p41_21
private def cap_adv320B1Span3p41_22_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_22_4_valid : cap_adv320B1Span3p41_22_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_22_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p41_22_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_22_5_valid : cap_adv320B1Span3p41_22_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_22_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p41_22 : ChartReplay 128 35 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 650000051425046841284488187824339652245672028013677994450317268868401095074511632940203995533765325399839390748678128634771140873254136131357587540156818506437988743212909325456257304111441189103393925425740637273621766722015529169114835117807875308377445640692579061417288793148817829390659586207073104730477231508974662079678772121562500775332257356566182563849053529877096333488631065532175069641262423464865527804320648336897885845649487232341133697217237788765048410421214801226776041878883528848689692037320423019121906717986952756864063469131291250166995012525290972480837527093686172713108611604335241352022474030432829456466948006427791558084685564573629748487440880659218452569700904064347131222922085178650636798627786738909376250543986604516934328771463034016763201418299494771914231504600350345423333435374177793253391078934515027778521105610394454812035104479569540122963853473699452648062344 j.val
  caps := ![cap_adv320B1Span3p41_1_1,cap_adv320B1Span3p41_1_2,cap_adv320B1Span3p41_1_3,cap_adv320B1Span3p41_4_4,cap_adv320B1Span3p41_22_4,cap_adv320B1Span3p41_22_5,cap_adv320B1Span3p41_4_7,cap_adv320B1Span3p41_1_0]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_22_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2282629682410853500488155146985390037297689149145629206837307815614620635315040732754343222221618642487546755940579177953720328514240935989126076863885527996127890129819566108626733707233612247199437167064868203823575407175119295925735020571717888 (-406382738973678535377/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3447080853312008549233874787554616707396025380610628836113829248223390453329471730013645624758507109278547559962550308276425607752749446293045812817695552275294301116318224063708499567515009787942517914363319338018163271292259086898773513699573891 (-1985117295514680234669/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2445163003057064832713010075918136785806259235226915293086084014230502577155148931792138692257401533850191411852285256691253024264058373946251678306687143182356534147317373836484614924578259600805695277163335073290321853259667539404379473423847682 (-1001655738451653364827/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2747090774718658181874717170295834507018440469821771896357110407773809062929727863039075681881246185579472326659829243883023855620916014980283375855792078500168791823396389040145569455134338784280590457863325876660633931606020031116389572438520066 (-1992586308477897923151/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3310907834675648519756240630973209504972982455775406273026486713542431972827192625372332357252522548830828370678677502952247273731532874293585263312222018028143702017922896159410903701409618743554546365935583480853128417543930633612490559837360257 (-1906697481451345191/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2387741162345936897373025749111702842631396836650719872961751504597673748042562570126460329835662883727501018342953768808252455844263918345551930119546580061959085091252292009449236717949144995989254928633104887690567883179307527020416631881413121 (-20268091481567072811/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_6 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2787983284870892091483131404426175333225595978277237919864875911056431897386365101154611261082266186410954200970739771565274908796861966063812312212650604930634282725618540370734764514973537695611498010632488755988794756678154554336997768355254401 (-1006163383956166327791/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_7 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2688487601481793299930925991741906496749027615026216951341523049497635371662050145119011527645858547245196612704281664413806513102251619815477005012455658387555133388968809182887204250147343157236057560442330523489752343594035380017686129430315139 (-1000673889844444843533/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_22_8 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 2036815987129738203936220778493231314486970163513556916167620189028889792742060170885622518037557731742648403505614418902953615249753928593282274423325692167588600405446274385916304130164729703081975747280550298086024891366248992642112232477823234 (-2041422793615729653981/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_22 : ChartTree 35 8 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv320B1Span3p41_22_0)
      (.split 0 true
        (.leaf leaf_adv320B1Span3p41_22_1)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv320B1Span3p41_22_2)
            (.leaf leaf_adv320B1Span3p41_22_3))
          (.leaf leaf_adv320B1Span3p41_22_4))))
    (.split 1 true
      (.leaf leaf_adv320B1Span3p41_22_5)
      (.split 0 false
        (.leaf leaf_adv320B1Span3p41_22_6)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p41_22_7)
          (.leaf leaf_adv320B1Span3p41_22_8))))

private theorem support_adv320B1Span3p41_22 : ∀ j, ((model_adv320B1Span3p41_22.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_22_0_valid : leaf_adv320B1Span3p41_22_0.Valid model_adv320B1Span3p41_22 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p41_22_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_1_valid : leaf_adv320B1Span3p41_22_1.Valid model_adv320B1Span3p41_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p41_22_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_2_valid : leaf_adv320B1Span3p41_22_2.Valid model_adv320B1Span3p41_22 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_adv320B1Span3p41_22_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_3_valid : leaf_adv320B1Span3p41_22_3.Valid model_adv320B1Span3p41_22 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p41_22_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_4_valid : leaf_adv320B1Span3p41_22_4.Valid model_adv320B1Span3p41_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span3p41_22_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_5_valid : leaf_adv320B1Span3p41_22_5.Valid model_adv320B1Span3p41_22 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p41_22_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_6_valid : leaf_adv320B1Span3p41_22_6.Valid model_adv320B1Span3p41_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p41_22_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_7_valid : leaf_adv320B1Span3p41_22_7.Valid model_adv320B1Span3p41_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p41_22_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_22_8_valid : leaf_adv320B1Span3p41_22_8.Valid model_adv320B1Span3p41_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p41_22_8 (by decide +kernel)

private theorem valid_adv320B1Span3p41_22 : tree_adv320B1Span3p41_22.Valid model_adv320B1Span3p41_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p41_22_0_valid,⟨leaf_adv320B1Span3p41_22_1_valid,⟨⟨leaf_adv320B1Span3p41_22_2_valid,leaf_adv320B1Span3p41_22_3_valid⟩,leaf_adv320B1Span3p41_22_4_valid⟩⟩⟩,⟨leaf_adv320B1Span3p41_22_5_valid,⟨leaf_adv320B1Span3p41_22_6_valid,⟨leaf_adv320B1Span3p41_22_7_valid,leaf_adv320B1Span3p41_22_8_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p41_22 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_22.orders model_adv320B1Span3p41_22.signs := by
    simpa only [model_adv320B1Span3p41_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_22.orders model_adv320B1Span3p41_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_22.orders model_adv320B1Span3p41_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_22.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p41_1_1_valid
    · exact cap_adv320B1Span3p41_1_2_valid
    · exact cap_adv320B1Span3p41_1_3_valid
    · exact cap_adv320B1Span3p41_4_4_valid
    · exact cap_adv320B1Span3p41_22_4_valid
    · exact cap_adv320B1Span3p41_22_5_valid
    · exact cap_adv320B1Span3p41_4_7_valid
    · exact cap_adv320B1Span3p41_1_0_valid
  have hExtra : model_adv320B1Span3p41_22.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_22.extra.bound := by
    simp only [model_adv320B1Span3p41_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_22.signs i (model_adv320B1Span3p41_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_22 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_22 valid_adv320B1Span3p41_22
private def cap_adv320B1Span3p41_23_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p41_23_6_valid : cap_adv320B1Span3p41_23_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p41_23_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p41_23 : ChartReplay 128 36 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 16701285213804988764107655294048337138373526957381348495501491343741796032539983948903821324235023189667110057915170851669377145747754292427570508594080976216868958399246081010588251072622416758539400319167066133447263877259080692097083874935565448943394182995335694441117112715047851734491533482214774546036166943657085877565124435460421707099373699130330590713665758041018117323125800072585103266931876445541760592488482998110236080483714829122730508105433515302997877408056721326004166764538185908691134742562027417658059461466816726969159926066753926706552640682846409093175619887656947627431716682935586335296887249719252627058256321543286960856801744784034072572705491034127714182978256216779631307908029026176775580269746206510665213267959506121756914654321342108130881562053627396149635689852967674980268062883076977583593165460138266807624778619200368889222389159970012234021915555983860726658400927992656881522858596873057 j.val
  caps := ![cap_adv320B1Span3p41_1_1,cap_adv320B1Span3p41_1_2,cap_adv320B1Span3p41_1_3,cap_adv320B1Span3p41_4_4,cap_adv320B1Span3p41_22_5,cap_adv320B1Span3p41_22_4,cap_adv320B1Span3p41_23_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_23_0 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2396800988346505149975562810509378680216226899212115033533466490493697963305633992302602905353634188226039127059634183691079296419198459979854459819062810530908121349411416545115223754397952241290914204761255896368481257050293374970637337147490433 (-2028969763286432494107/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_1 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3428218082358646571620774483342722001264485215074347958440844234668865827762665167068970448315447474924813160411594562421138164969302305858194335232822567679042214104941280338788097377191186690044881760186232471216563890252433142895216044100055171 (-246781819711950360573/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_2 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2490213358818306750187187830690350329471894204844217757458091852657981876255688494606021018207198745988275213232310761588457740217775550830467914447544731600867840682377804973835014743312442499856114067739758613370045392706650390913239756585705730 (-2040596104907433824487/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_3 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2306615311733863096619207918297243787925564837370732738417366937644266143505473378505172157130288996172280538325692487951294235743393796854669761066835948207344988838585418991424552495760143820302320539768200371328487684890760129254948096995557889 (-50612956133073312177/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_4 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2433081967438980481144035874177858756502797766771932272047789545285775030272798160656484609541524828146883779682908234467051246731768729340287352493634318756023223242670165137825847970839953857467459341628304235487614079278829482015815000533672065 (-255316095000846905643/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_5 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2409822604703595774364763977786567980369963971758877435502897311816037944195483205196549204768669062271046116358247613302916583156838263975693298087909057256425776838151325819142670643812975430147039628090179894290147415075321464577495138270662787 (-2006298054199632798759/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_6 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1514624632396353151402190949449797069275556922302111402365203689883746780144470311932929144774386089129233706524888188170643096214887021658092841843910652846220012121280341974403053902917608930178102646803549051373268718577067129875408112506495234 (-204135293049469816809/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_7 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1847689296531701817560181049101160841481925538970866801159814966615706120380301285220150034160309884775954070860282161999702703983654640922306775061053422356622074213936247494488913133121153592349070475318775330062183746376820144162639387782439426 (-25213048138888195791/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_8 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 2583452647431099781327431283121901270460971307458354303145613065743512502096910388103006920648492512296375539587527143200182630073818649116044610264094673593084495947499678692552122990222652269869322525741795261966208236215598162176605379033264263 (-402236199276653895831/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_9 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 3357440807817883107550818146369347533158203775296807011345392698405752191175241991633653196787557328664981202785547079996845912252045863451840083006246347071267850550426827641677792213003088369442049630078065321173302104387826176558726132987023491 (-48337376996666703/12500000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_10 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1782159046082467446659006857460416099150408742677914145799618674177007096076666056448012533280246995905555747398280133209344633430880334803216931592616241278336679847367650728761242859447458084945364643081319217641683474771052112152786978660839938 (-2040630093578145033627/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p41_23_11 : ReplayLeaf 36 7 := (decodeReplayLeaf 16 1517811604685162964608945405108553929254254449686282310442044265082166823355150476727708244528864375277410890247946682200118893769444089548644188237637562033138539962547102266573299727643282848697542354302149190408144575330113323752956433604968962 (-2037989490845041303737/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_23 : ChartTree 36 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B1Span3p41_23_0)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p41_23_1)
          (.leaf leaf_adv320B1Span3p41_23_2)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p41_23_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p41_23_4)
            (.split 0 true
              (.leaf leaf_adv320B1Span3p41_23_5)
              (.leaf leaf_adv320B1Span3p41_23_6)))
          (.leaf leaf_adv320B1Span3p41_23_7))))
    (.split 1 true
      (.leaf leaf_adv320B1Span3p41_23_8)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p41_23_9)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p41_23_10)
          (.leaf leaf_adv320B1Span3p41_23_11))))

private theorem support_adv320B1Span3p41_23 : ∀ j, ((model_adv320B1Span3p41_23.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_23_0_valid : leaf_adv320B1Span3p41_23_0.Valid model_adv320B1Span3p41_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p41_23_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_1_valid : leaf_adv320B1Span3p41_23_1.Valid model_adv320B1Span3p41_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p41_23_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_2_valid : leaf_adv320B1Span3p41_23_2.Valid model_adv320B1Span3p41_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p41_23_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_3_valid : leaf_adv320B1Span3p41_23_3.Valid model_adv320B1Span3p41_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p41_23_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_4_valid : leaf_adv320B1Span3p41_23_4.Valid model_adv320B1Span3p41_23 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p41_23_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_5_valid : leaf_adv320B1Span3p41_23_5.Valid model_adv320B1Span3p41_23 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p41_23_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_6_valid : leaf_adv320B1Span3p41_23_6.Valid model_adv320B1Span3p41_23 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p41_23_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_7_valid : leaf_adv320B1Span3p41_23_7.Valid model_adv320B1Span3p41_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p41_23_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_8_valid : leaf_adv320B1Span3p41_23_8.Valid model_adv320B1Span3p41_23 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) leaf_adv320B1Span3p41_23_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_9_valid : leaf_adv320B1Span3p41_23_9.Valid model_adv320B1Span3p41_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span3p41_23_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_10_valid : leaf_adv320B1Span3p41_23_10.Valid model_adv320B1Span3p41_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv320B1Span3p41_23_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p41_23_11_valid : leaf_adv320B1Span3p41_23_11.Valid model_adv320B1Span3p41_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p41_23_11 (by decide +kernel)

private theorem valid_adv320B1Span3p41_23 : tree_adv320B1Span3p41_23.Valid model_adv320B1Span3p41_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p41_23_0_valid,⟨leaf_adv320B1Span3p41_23_1_valid,leaf_adv320B1Span3p41_23_2_valid⟩⟩,⟨leaf_adv320B1Span3p41_23_3_valid,⟨⟨leaf_adv320B1Span3p41_23_4_valid,⟨leaf_adv320B1Span3p41_23_5_valid,leaf_adv320B1Span3p41_23_6_valid⟩⟩,leaf_adv320B1Span3p41_23_7_valid⟩⟩⟩,⟨leaf_adv320B1Span3p41_23_8_valid,⟨leaf_adv320B1Span3p41_23_9_valid,⟨leaf_adv320B1Span3p41_23_10_valid,leaf_adv320B1Span3p41_23_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p41_23 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_23.orders model_adv320B1Span3p41_23.signs := by
    simpa only [model_adv320B1Span3p41_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_23.orders model_adv320B1Span3p41_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_23.orders model_adv320B1Span3p41_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_23.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p41_1_1_valid
    · exact cap_adv320B1Span3p41_1_2_valid
    · exact cap_adv320B1Span3p41_1_3_valid
    · exact cap_adv320B1Span3p41_4_4_valid
    · exact cap_adv320B1Span3p41_22_5_valid
    · exact cap_adv320B1Span3p41_22_4_valid
    · exact cap_adv320B1Span3p41_23_6_valid
  have hExtra : model_adv320B1Span3p41_23.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_23.extra.bound := by
    simp only [model_adv320B1Span3p41_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_23.signs i (model_adv320B1Span3p41_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_23 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_23 valid_adv320B1Span3p41_23

private def model_adv320B1Span3p41_24 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 165136149180254281020869459491230450572895599802815073837535547511708020149475107599936472811911904702661520045690179193561644597058499372468224377922594059960922323669400193536428429183158599723689870120810575458338 (-1928840871125591670333/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_24 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_24_0

private theorem support_adv320B1Span3p41_24 : ∀ j, ((model_adv320B1Span3p41_24.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_24_0_valid : leaf_adv320B1Span3p41_24_0.Valid model_adv320B1Span3p41_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_24_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_24 : tree_adv320B1Span3p41_24.Valid model_adv320B1Span3p41_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_24_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_24 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_24.orders model_adv320B1Span3p41_24.signs := by
    simpa only [model_adv320B1Span3p41_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_24.orders model_adv320B1Span3p41_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_24.orders model_adv320B1Span3p41_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_24.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_24.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_24.extra.bound := by
    simp only [model_adv320B1Span3p41_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_24.signs i (model_adv320B1Span3p41_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_24 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_24 valid_adv320B1Span3p41_24

private def model_adv320B1Span3p41_25 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p41_25_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 165136149180254272338283479278297405356651366004486997608914928769601984354628443451881966961441216319067323727025903618996197634809706820302452782101948414916500205199832636104481303428244339417103750940451901919266 (-385768177620816070827/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p41_25 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p41_25_0

private theorem support_adv320B1Span3p41_25 : ∀ j, ((model_adv320B1Span3p41_25.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p41_25_0_valid : leaf_adv320B1Span3p41_25_0.Valid model_adv320B1Span3p41_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p41_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p41_25_0 (by decide +kernel)

private theorem valid_adv320B1Span3p41_25 : tree_adv320B1Span3p41_25.Valid model_adv320B1Span3p41_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p41_25_0_valid

theorem middlePrimal_replay_adv320B1Span3p41_25 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p41_25.orders model_adv320B1Span3p41_25.signs := by
    simpa only [model_adv320B1Span3p41_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p41_25.orders model_adv320B1Span3p41_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p41_25.orders model_adv320B1Span3p41_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p41_25.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p41_25.extra.eval (chartPoint p X)≤model_adv320B1Span3p41_25.extra.bound := by
    simp only [model_adv320B1Span3p41_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p41_25.signs i (model_adv320B1Span3p41_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p41_25 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p41_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p41_25 valid_adv320B1Span3p41_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 26) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 26 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 26 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p41_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_8 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_9 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_10 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_11 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_12 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_13 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_14 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_15 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_16 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_17 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_18 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_19 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_20 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_21 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_22 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_23 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_24 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p41_25 p ha hb X h

#print axioms solution
