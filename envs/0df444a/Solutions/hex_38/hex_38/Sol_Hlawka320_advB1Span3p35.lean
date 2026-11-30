-- Prove2me | solution 1 for Hlawka320.advB1Span3p35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:33:41.088136+00:00
-- url     : https://prove2.me/submissions/6407b4d7-0737-4cd1-820e-df2c90c87cc2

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
private def cap_adv320B1Span3p35_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_0_valid : cap_adv320B1Span3p35_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_1_valid : cap_adv320B1Span3p35_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_2_valid : cap_adv320B1Span3p35_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_3_valid : cap_adv320B1Span3p35_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_4_valid : cap_adv320B1Span3p35_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_5_valid : cap_adv320B1Span3p35_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p35_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p35_0_6_valid : cap_adv320B1Span3p35_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p35_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p35_0 : ChartReplay 128 33 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 152842264645068051607972691812559825281870865015629084899636251271948931837089157246407976237314265325548608144144338652016603095649570006741806814914535585435521170447868714945385457873453857617952086915983735335300930221886878665190146556110937457665783365308270406683329045171156451684006459417531680145966222137099357247696373511152388409025464451213621998906075103867488701732760476417676576946988543365106994338918095816032938470049169867327776596559216449052115094159929921544761072766169603313461035719484894339961859274362084089543011657571180766793593250591187576053261097773998278762869147522539487358161769077886799375307567955509868748131971783180561997198486281894154049486030586529398452123598312195679369688374308918730849327616308293868286505251164603698796599343253902883453429907634213358169042638941512626856223561597902529888249569572 j.val
  caps := ![cap_adv320B1Span3p35_0_0,cap_adv320B1Span3p35_0_1,cap_adv320B1Span3p35_0_2,cap_adv320B1Span3p35_0_3,cap_adv320B1Span3p35_0_4,cap_adv320B1Span3p35_0_5,cap_adv320B1Span3p35_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p35_0_0 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 2080842958957121706394609385625928512626237044651275418882327102301142260646715704228940386810408665380855546531114026685786120789518780621972461585624866810184814943363306946229733975185841051050202759016604375454075764278780734994614632109515008 (-19969659188866935051/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_1 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1572317335146885231275731576840478912755072805628815989207400397295822492622633173938192151492769024287072810658326131539920507906529037527412880597936903245379893948829608810629768763260341679536814100252075561219391124228196171434366162050330880 (-1014305773848919104159/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_2 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3334877210713478899158168640562867497308741241057322694294683245404849339728335918293237844525594389867787948005485522879121559733619800924956077256419906665916165809519699327815482188182287541604333360219056033632648257881268751384123429480222850 (-494806907399427633/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_3 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1885072243150005188813788567154787520019489587294100524659758536611338156685298879385927375799023937687882686132841949899738910374690325794909900484844853255249324962357151504867329766144913708577583402825122433463953817091170583938949336250728577 (-1969502834702589744927/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_4 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1706047177666879284803853028024888414378550527575921793167101057219963599343909098547894778385946620780301183396115677732011638510776515366534735011189418566516758912807634498940775722357133468074284340671115534094484298575656128309001367436263553 (-2009336553230135531793/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_5 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 1374196326580697660749556834964516306813824685817940010184101646420491912706918579647033055276500323892108009023519585538281955121458160198670099300675962442749463008642199741906337655292450495801694016456535097897497298826126869955536100601041157 (-204149128721378859201/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_6 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3384391619809014499187271465461046468507045392423067655995474625593721676789155115155880495120520215780452719371106789803923047764499250079175311184556972274539700273885756865026571536559677410919210728382449089057838510031719540030108107195150466 (-249862875118287639987/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p35_0_7 : ReplayLeaf 33 7 := (decodeReplayLeaf 16 3321800505096522432145746437891146938322370878484715330533694221543337491915050085981405980289282563003277953317985432151947600893521761858753012730868607993902989119134549052716051301825868420208106209900924735632209683182161310413086324078317698 (-382594083096696963/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p35_0 : ChartTree 33 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B1Span3p35_0_0)
            (.leaf leaf_adv320B1Span3p35_0_1))
          (.leaf leaf_adv320B1Span3p35_0_2))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p35_0_3)
          (.split 0 false
            (.leaf leaf_adv320B1Span3p35_0_4)
            (.leaf leaf_adv320B1Span3p35_0_5))))
      (.leaf leaf_adv320B1Span3p35_0_6))
    (.leaf leaf_adv320B1Span3p35_0_7)

private theorem support_adv320B1Span3p35_0 : ∀ j, ((model_adv320B1Span3p35_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p35_0_0_valid : leaf_adv320B1Span3p35_0_0.Valid model_adv320B1Span3p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p35_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_1_valid : leaf_adv320B1Span3p35_0_1.Valid model_adv320B1Span3p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p35_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_2_valid : leaf_adv320B1Span3p35_0_2.Valid model_adv320B1Span3p35_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span3p35_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_3_valid : leaf_adv320B1Span3p35_0_3.Valid model_adv320B1Span3p35_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p35_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_4_valid : leaf_adv320B1Span3p35_0_4.Valid model_adv320B1Span3p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p35_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_5_valid : leaf_adv320B1Span3p35_0_5.Valid model_adv320B1Span3p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p35_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_6_valid : leaf_adv320B1Span3p35_0_6.Valid model_adv320B1Span3p35_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p35_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p35_0_7_valid : leaf_adv320B1Span3p35_0_7.Valid model_adv320B1Span3p35_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p35_0_7 (by decide +kernel)

private theorem valid_adv320B1Span3p35_0 : tree_adv320B1Span3p35_0.Valid model_adv320B1Span3p35_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p35_0_0_valid,leaf_adv320B1Span3p35_0_1_valid⟩,leaf_adv320B1Span3p35_0_2_valid⟩,⟨leaf_adv320B1Span3p35_0_3_valid,⟨leaf_adv320B1Span3p35_0_4_valid,leaf_adv320B1Span3p35_0_5_valid⟩⟩⟩,leaf_adv320B1Span3p35_0_6_valid⟩,leaf_adv320B1Span3p35_0_7_valid⟩

theorem middlePrimal_replay_adv320B1Span3p35_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p35_0.orders model_adv320B1Span3p35_0.signs := by
    simpa only [model_adv320B1Span3p35_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p35_0.orders model_adv320B1Span3p35_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p35_0.orders model_adv320B1Span3p35_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p35_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p35_0_0_valid
    · exact cap_adv320B1Span3p35_0_1_valid
    · exact cap_adv320B1Span3p35_0_2_valid
    · exact cap_adv320B1Span3p35_0_3_valid
    · exact cap_adv320B1Span3p35_0_4_valid
    · exact cap_adv320B1Span3p35_0_5_valid
    · exact cap_adv320B1Span3p35_0_6_valid
  have hExtra : model_adv320B1Span3p35_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p35_0.extra.bound := by
    simp only [model_adv320B1Span3p35_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p35_0.signs i (model_adv320B1Span3p35_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p35_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p35_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p35_0 valid_adv320B1Span3p35_0

private def model_adv320B1Span3p35_1 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p35_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 127131659586290077801703545283200749494381591789801279872889777795710666961847106508301437779432325814953095468957410652781766181388712710255653250360703348913569174905996589339882462471898361624307899551081798176769 (-1861980021290042330083/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p35_1 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p35_1_0

private theorem support_adv320B1Span3p35_1 : ∀ j, ((model_adv320B1Span3p35_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p35_1_0_valid : leaf_adv320B1Span3p35_1_0.Valid model_adv320B1Span3p35_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p35_1_0 (by decide +kernel)

private theorem valid_adv320B1Span3p35_1 : tree_adv320B1Span3p35_1.Valid model_adv320B1Span3p35_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p35_1_0_valid

theorem middlePrimal_replay_adv320B1Span3p35_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p35_1.orders model_adv320B1Span3p35_1.signs := by
    simpa only [model_adv320B1Span3p35_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p35_1.orders model_adv320B1Span3p35_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p35_1.orders model_adv320B1Span3p35_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p35_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p35_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p35_1.extra.bound := by
    simp only [model_adv320B1Span3p35_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p35_1.signs i (model_adv320B1Span3p35_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p35_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p35_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p35_1 valid_adv320B1Span3p35_1

private def model_adv320B1Span3p35_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p35_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 127131659586290077801703545283200749494381591789801279872889777821198020669977402990491071812682359357316446650311127680531157933979823064184294890500779368401207626236637972699092786378196435621098559614175238029346 (-1861980036231458842083/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p35_2 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p35_2_0

private theorem support_adv320B1Span3p35_2 : ∀ j, ((model_adv320B1Span3p35_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p35_2_0_valid : leaf_adv320B1Span3p35_2_0.Valid model_adv320B1Span3p35_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p35_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p35_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p35_2 : tree_adv320B1Span3p35_2.Valid model_adv320B1Span3p35_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p35_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p35_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p35_2.orders model_adv320B1Span3p35_2.signs := by
    simpa only [model_adv320B1Span3p35_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p35_2.orders model_adv320B1Span3p35_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p35_2.orders model_adv320B1Span3p35_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p35_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p35_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p35_2.extra.bound := by
    simp only [model_adv320B1Span3p35_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p35_2.signs i (model_adv320B1Span3p35_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p35_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p35_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p35_2 valid_adv320B1Span3p35_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p35_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p35_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p35_2 p ha hb X h

#print axioms solution
