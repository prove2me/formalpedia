-- Prove2me | solution 1 for Hlawka320.advB1Span3p30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:29:43.469179+00:00
-- url     : https://prove2.me/submissions/95d34af5-45b0-40eb-8a91-f3ada263d77d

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
private def cap_adv320B1Span3p30_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p30_0_0_valid : cap_adv320B1Span3p30_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p30_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p30_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p30_0_1_valid : cap_adv320B1Span3p30_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p30_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p30_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p30_0_2_valid : cap_adv320B1Span3p30_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p30_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p30_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p30_0_3_valid : cap_adv320B1Span3p30_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p30_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p30_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p30_0_4_valid : cap_adv320B1Span3p30_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p30_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p30_0 : ChartReplay 128 16 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 614120833447784777068556003298893164788770956118899646520987158501966501470690869708039945321160568213809394111608335477133187499453960556832910849781147100594582365915085509199795661458177481961584701409652401767345610452550023140140330562856441364597105523291939043452658786945511698743954952974678606576405419628469257970854149823720541777837676236338874565361323998248208757580506739509481335774952600457664783 j.val
  caps := ![cap_adv320B1Span3p30_0_0,cap_adv320B1Span3p30_0_1,cap_adv320B1Span3p30_0_2,cap_adv320B1Span3p30_0_3,cap_adv320B1Span3p30_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p30_0_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3031313613620524320132062127505557091481132423667133146229170672009715171358763075532101879305758336213463384735075261071328917258855710352862367941107409537137295705277171697726315346459795389547598071059533883783162947687689896358841641738473728 (-125108312021010119373/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_0_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3325201010128771393839353609567641994147518344758270839133940342887421964455264913469823084921783663839379421953347761508323191059041647524116761050690684009684941894406450174339742691840315989597933091960060878544526589845398589174803784308691072 (-1914928719790138368699/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_0_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 1268585500924157533745393577533718111704780590316302886330407510324083454722459949745571444764452783705546087030125878065111959363178491566843686083911405535613395669906566824878328499995250526437714680097641230628053867786034979038071948294852866 (-2027580961729943813463/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_0_3 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3370717293398511651532158108831258311180587368279705609439647084494057975373638176307736877259136103677480892390702977594091192528199800284016293672130440904925133327364549145790777301088435178415934955544302263779493055596833514633332089178243202 (-194114075212240095519/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_0_4 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3215147828231776379933835290153092911609939277324723277014861471073976924553019381123126942537219505791091025976292028037754842376687837035489207150645582461375726849821179697671507487762278633307472257287948486391727554220639991826171686524887170 (-998628652361383804287/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p30_0 : ChartTree 16 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p30_0_0)
          (.leaf leaf_adv320B1Span3p30_0_1))
        (.leaf leaf_adv320B1Span3p30_0_2))
      (.leaf leaf_adv320B1Span3p30_0_3))
    (.leaf leaf_adv320B1Span3p30_0_4)

private theorem support_adv320B1Span3p30_0 : ∀ j, ((model_adv320B1Span3p30_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p30_0_0_valid : leaf_adv320B1Span3p30_0_0.Valid model_adv320B1Span3p30_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p30_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_0_1_valid : leaf_adv320B1Span3p30_0_1.Valid model_adv320B1Span3p30_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p30_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_0_2_valid : leaf_adv320B1Span3p30_0_2.Valid model_adv320B1Span3p30_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p30_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_0_3_valid : leaf_adv320B1Span3p30_0_3.Valid model_adv320B1Span3p30_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p30_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_0_4_valid : leaf_adv320B1Span3p30_0_4.Valid model_adv320B1Span3p30_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p30_0_4 (by decide +kernel)

private theorem valid_adv320B1Span3p30_0 : tree_adv320B1Span3p30_0.Valid model_adv320B1Span3p30_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p30_0_0_valid,leaf_adv320B1Span3p30_0_1_valid⟩,leaf_adv320B1Span3p30_0_2_valid⟩,leaf_adv320B1Span3p30_0_3_valid⟩,leaf_adv320B1Span3p30_0_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p30_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p30_0.orders model_adv320B1Span3p30_0.signs := by
    simpa only [model_adv320B1Span3p30_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p30_0.orders model_adv320B1Span3p30_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p30_0.orders model_adv320B1Span3p30_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p30_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p30_0_0_valid
    · exact cap_adv320B1Span3p30_0_1_valid
    · exact cap_adv320B1Span3p30_0_2_valid
    · exact cap_adv320B1Span3p30_0_3_valid
    · exact cap_adv320B1Span3p30_0_4_valid
  have hExtra : model_adv320B1Span3p30_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p30_0.extra.bound := by
    simp only [model_adv320B1Span3p30_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p30_0.signs i (model_adv320B1Span3p30_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p30_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p30_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p30_0 valid_adv320B1Span3p30_0
private def model_adv320B1Span3p30_1 : ChartReplay 128 17 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 65996560991884015554811311484423895132456296669932076284160699320154903998714912822185124520973989012436575068497852169179382764437391311581657759144427005340765789470524398876203737920154991260463931906571273206507901767384284605853165401079999238437383156289765369553167690576540170098674226500673034323963236067257411091769462990508655213001300685369912820120638500402632892302009608059584072863133015110508208717402180265268596787889789 j.val
  caps := ![cap_adv320B1Span3p30_0_0,cap_adv320B1Span3p30_0_1,cap_adv320B1Span3p30_0_3,cap_adv320B1Span3p30_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p30_1_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 1321771928264631273358090988446323311685014437764569735676929897464874518543470051701196351984379061624467558089887185289187431410137628866523925860161698109221065493321252624990436973780031658256004044066055334808639807861020256856711374673207552 (-2002678360775078484537/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_1_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 2779933637009974625934436681811866490600917345522689917568044031361632702324289759644206808505006904661101816128196667043718634417573209326559393298997572756367676542858518768081769474260369801893585895566958701593355681050830462389895662466609281 (-1992056847477975309/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_1_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3401096376450741421615324301044402983858345764596969789043999871099654796458062123300412716683990503887094191289022530231499077101844451050274390535792618335453692858237531244026227293223046932549354118835628425743920806314915354438039810204807426 (-979317805052342146191/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_1_3 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 992050622194088310681819495722056839506366385004268414850190592328898263569446812054918004986492803371325151409820527112468513653856617156672646903882034192428452729979655595366357988302058821205947917969049770496056274345906392507571939082002566 (-100172680569173183541/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_1_4 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3433091515313415184740964737087088053559872489733951098901875990491917297425734360735068773714202836382001063452705213964052201353760235754269678572252302759427501535941459656348455366611338527900837053566068161296544167651341339414259866621239426 (-39681001671381413379/10000000000000000000:ℚ) true)

private def tree_adv320B1Span3p30_1 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p30_1_0)
          (.leaf leaf_adv320B1Span3p30_1_1))
        (.leaf leaf_adv320B1Span3p30_1_2))
      (.leaf leaf_adv320B1Span3p30_1_3))
    (.leaf leaf_adv320B1Span3p30_1_4)

private theorem support_adv320B1Span3p30_1 : ∀ j, ((model_adv320B1Span3p30_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p30_1_0_valid : leaf_adv320B1Span3p30_1_0.Valid model_adv320B1Span3p30_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p30_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_1_1_valid : leaf_adv320B1Span3p30_1_1.Valid model_adv320B1Span3p30_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p30_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_1_2_valid : leaf_adv320B1Span3p30_1_2.Valid model_adv320B1Span3p30_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p30_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_1_3_valid : leaf_adv320B1Span3p30_1_3.Valid model_adv320B1Span3p30_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p30_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_1_4_valid : leaf_adv320B1Span3p30_1_4.Valid model_adv320B1Span3p30_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p30_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p30_1 : tree_adv320B1Span3p30_1.Valid model_adv320B1Span3p30_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p30_1_0_valid,leaf_adv320B1Span3p30_1_1_valid⟩,leaf_adv320B1Span3p30_1_2_valid⟩,leaf_adv320B1Span3p30_1_3_valid⟩,leaf_adv320B1Span3p30_1_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p30_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p30_1.orders model_adv320B1Span3p30_1.signs := by
    simpa only [model_adv320B1Span3p30_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p30_1.orders model_adv320B1Span3p30_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p30_1.orders model_adv320B1Span3p30_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p30_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p30_0_0_valid
    · exact cap_adv320B1Span3p30_0_1_valid
    · exact cap_adv320B1Span3p30_0_3_valid
    · exact cap_adv320B1Span3p30_0_4_valid
  have hExtra : model_adv320B1Span3p30_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p30_1.extra.bound := by
    simp only [model_adv320B1Span3p30_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p30_1.signs i (model_adv320B1Span3p30_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p30_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p30_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p30_1 valid_adv320B1Span3p30_1
private def model_adv320B1Span3p30_2 : ChartReplay 128 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 562016216687920513909212247605112684120238010953974549313449726770569895055854028905457970364650282462202311862121591891834188042403409983889042285469928692312766788594846620156944170403689914261996247597625640409117063764934535754526059428295056469552036611769208110332716930241962208504186540940300550793058423410845189063256120042046227288300509576699978045553849167644861749797324580488976795440591645469166686662675579317267546566649882803893952524832616537747154156330635348476277802287 j.val
  caps := ![cap_adv320B1Span3p30_0_0,cap_adv320B1Span3p30_0_1,cap_adv320B1Span3p30_0_2,cap_adv320B1Span3p30_0_3,cap_adv320B1Span3p30_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p30_2_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 400095114362835189143560756359332368788638842257237458309208550709458002355880592156578662728039349585597322318896430127977356894583880791684232928243410261061023074637035170873411594734459508181347734542259963610603783695649952317729200763273472 (-2004080336563695593499/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_2_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1336095266064290642565244817340730234736214049994660250430473260988874693303076155130794093856925750242667839070511371267394932426020722023018096265953618601641591170853511933653071878400655729524852782932632479996959470533546803742462354988052609 (-407847370583168904321/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_2_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2074827107592095178406753668234809021493433687662255477676838695690477138971232378741415462247446818174231839291775482855036786056660342951916729541817390907090362794318664542685612487457357021265982225072918698350855886867314608948398601253134466 (-63075128708222741187/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_2_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1696737066702696288604422037606884806310462200657246058924336326311113986741637921661949223257831600608565662233867497004621934250170255863951029516944742767180639376525914322522982682997137913521535189559683956515500492140911689674913957015343363 (-2029626433150897903689/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_2_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1927039866441814885359988496813961938905092615737961973974859536470802857095409206412730376485532739909348130086688222764305993469338223704121711816345048937844774299424297358391308258019280407224805847158621880626989556991530024271015797956591746 (-997292095771239371859/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p30_2 : ChartTree 19 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p30_2_0)
          (.leaf leaf_adv320B1Span3p30_2_1))
        (.leaf leaf_adv320B1Span3p30_2_2))
      (.leaf leaf_adv320B1Span3p30_2_3))
    (.leaf leaf_adv320B1Span3p30_2_4)

private theorem support_adv320B1Span3p30_2 : ∀ j, ((model_adv320B1Span3p30_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p30_2_0_valid : leaf_adv320B1Span3p30_2_0.Valid model_adv320B1Span3p30_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p30_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_2_1_valid : leaf_adv320B1Span3p30_2_1.Valid model_adv320B1Span3p30_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p30_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_2_2_valid : leaf_adv320B1Span3p30_2_2.Valid model_adv320B1Span3p30_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p30_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_2_3_valid : leaf_adv320B1Span3p30_2_3.Valid model_adv320B1Span3p30_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p30_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_2_4_valid : leaf_adv320B1Span3p30_2_4.Valid model_adv320B1Span3p30_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p30_2_4 (by decide +kernel)

private theorem valid_adv320B1Span3p30_2 : tree_adv320B1Span3p30_2.Valid model_adv320B1Span3p30_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p30_2_0_valid,leaf_adv320B1Span3p30_2_1_valid⟩,leaf_adv320B1Span3p30_2_2_valid⟩,leaf_adv320B1Span3p30_2_3_valid⟩,leaf_adv320B1Span3p30_2_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p30_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p30_2.orders model_adv320B1Span3p30_2.signs := by
    simpa only [model_adv320B1Span3p30_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p30_2.orders model_adv320B1Span3p30_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p30_2.orders model_adv320B1Span3p30_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p30_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p30_0_0_valid
    · exact cap_adv320B1Span3p30_0_1_valid
    · exact cap_adv320B1Span3p30_0_2_valid
    · exact cap_adv320B1Span3p30_0_3_valid
    · exact cap_adv320B1Span3p30_0_4_valid
  have hExtra : model_adv320B1Span3p30_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p30_2.extra.bound := by
    simp only [model_adv320B1Span3p30_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p30_2.signs i (model_adv320B1Span3p30_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p30_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p30_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p30_2 valid_adv320B1Span3p30_2
private def model_adv320B1Span3p30_3 : ChartReplay 128 16 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 945197301673206075137412326626668125890800475795214970502428788224351717298124087883494554871307473256481350766479893931783553243135418479060434625350052743388277950789787190515362491872982332831567367518976313499634874979844961106864350938141220410935997022221984953768835160932624994762094606844392282642532193500711687734961740463982024552209884913978546275456447857665181196012130805653116304768168542029293767 j.val
  caps := ![cap_adv320B1Span3p30_0_0,cap_adv320B1Span3p30_0_4,cap_adv320B1Span3p30_0_1,cap_adv320B1Span3p30_0_2,cap_adv320B1Span3p30_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p30_3_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 813574469742831658334360349213913040800078446958035378650677004662473447227620062433203691226920322691946236874905477059080645276133798743898151336597673833507937716808156675110391912699416273931337024128131941960343026062111324501774062435995904 (-2002566154709053314777/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_3_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 2184398082648481252809483724498091898071977989622110227628445063019268524946000845892297852974045374336561578550802714942893927076507263814331387664919485077955517714665241485312632347468901790400514097885359543569353626935486227032121772812558466 (-192020106846070424859/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_3_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 945769731253734612771818138763369027695457836020151364009894556596047815417052646554951598811076540431690806626929087266357465234057581770295620647967827800318356139398813574998192260106483314339215092177208644090239206080688758318376506773016835 (-404073590149979527911/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_3_3 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3373864726445487971243438280495600046199047480119970983173953943218185983834184179867465601067122828974786573516996537445871217478988674842165775562495760357018226575182479769263887575757568692029032851875935445155444772878853684513669218511732866 (-1942953331508251821501/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p30_3_4 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3075154375935483998219453902559867960645511166429226114034783459388431556363057164162455959200970347376054415056214050285923592773114215412474478671451636088919734353558124348326687465907116493133805709614177544373682506087469962380475212221755522 (-30800091340951293831/7812500000000000000:ℚ) true)

private def tree_adv320B1Span3p30_3 : ChartTree 16 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p30_3_0)
          (.leaf leaf_adv320B1Span3p30_3_1))
        (.leaf leaf_adv320B1Span3p30_3_2))
      (.leaf leaf_adv320B1Span3p30_3_3))
    (.leaf leaf_adv320B1Span3p30_3_4)

private theorem support_adv320B1Span3p30_3 : ∀ j, ((model_adv320B1Span3p30_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p30_3_0_valid : leaf_adv320B1Span3p30_3_0.Valid model_adv320B1Span3p30_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p30_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_3_1_valid : leaf_adv320B1Span3p30_3_1.Valid model_adv320B1Span3p30_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p30_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_3_2_valid : leaf_adv320B1Span3p30_3_2.Valid model_adv320B1Span3p30_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p30_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_3_3_valid : leaf_adv320B1Span3p30_3_3.Valid model_adv320B1Span3p30_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p30_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p30_3_4_valid : leaf_adv320B1Span3p30_3_4.Valid model_adv320B1Span3p30_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p30_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p30_3_4 (by decide +kernel)

private theorem valid_adv320B1Span3p30_3 : tree_adv320B1Span3p30_3.Valid model_adv320B1Span3p30_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p30_3_0_valid,leaf_adv320B1Span3p30_3_1_valid⟩,leaf_adv320B1Span3p30_3_2_valid⟩,leaf_adv320B1Span3p30_3_3_valid⟩,leaf_adv320B1Span3p30_3_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p30_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p30_3.orders model_adv320B1Span3p30_3.signs := by
    simpa only [model_adv320B1Span3p30_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p30_3.orders model_adv320B1Span3p30_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p30_3.orders model_adv320B1Span3p30_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p30_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p30_0_0_valid
    · exact cap_adv320B1Span3p30_0_4_valid
    · exact cap_adv320B1Span3p30_0_1_valid
    · exact cap_adv320B1Span3p30_0_2_valid
    · exact cap_adv320B1Span3p30_0_3_valid
  have hExtra : model_adv320B1Span3p30_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p30_3.extra.bound := by
    simp only [model_adv320B1Span3p30_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p30_3.signs i (model_adv320B1Span3p30_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p30_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p30_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p30_3 valid_adv320B1Span3p30_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p30_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p30_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p30_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p30_3 p ha hb X h

#print axioms solution
