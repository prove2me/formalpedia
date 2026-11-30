-- Prove2me | solution 1 for Hlawka320.advB1Span3p62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:12:32.093657+00:00
-- url     : https://prove2.me/submissions/da1eca70-1b5c-415b-984a-0b16715d6d50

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
private def cap_adv320B1Span3p62_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_0_0_valid : cap_adv320B1Span3p62_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p62_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_0_1_valid : cap_adv320B1Span3p62_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p62_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_0_2_valid : cap_adv320B1Span3p62_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p62_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_0_3_valid : cap_adv320B1Span3p62_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p62_0 : ChartReplay 128 64 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3347136154962629356904634319975333043290266058336235965532233722769992965821290539189504634111138175148526099162906916434815112979078260437308928966088280949596732219385451007222942681205465808112238619874744372748266859039890577555731534743923524595291178657436022153329140279925805557938005029057435799763752262236240605300011615345606238949896252384705650545432144021450754372551086997406085791269036964318420281569121594579587244584801517054939166834114835785506516790273024746917006481150199231394291077212152210734556830500104203119247992865825255620131395700099606394020558320568212720634278154331996916264373643722642724640868626732326220555178969707841232914811957603671757454512686358710606939990328054524133330700933670623953233593359416976012901064609458194774744423606248186635188240664826106013515397287592640644150697453652511477192344199197986397903315438108383250029198688360508848726227839442551468312307549681094446073116560660182991421506999483935546729684209748212503432732724155812968209012282360292909220542409924395448067531257736945770253644385155082058100138858717512977885623665114235821976388083669037346212485058499706922040388659269901341555903031824496812074988954952886066801267913471111247904979237119598591593322463225654200753098140974255936898452256982360727743197340484697973081308819414390731821925647625617337931623392131767196809822897502226292364336587295456000592029294750812585853449646397442907247799720454360992417375772987225812109747236338560168962416387890566703811901529809185412363378253878260429157705121076021259341325328051862213937856188483905088241921843368132190786496373363336757607802691428141771400 j.val
  caps := ![cap_adv320B1Span3p62_0_0,cap_adv320B1Span3p62_0_1,cap_adv320B1Span3p62_0_2,cap_adv320B1Span3p62_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p62_0_0 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 480748682015155792056751009492646820434562307962764484290841811209494740943702434266470939935530548640367596680928819886502839545421706698670482861855274072371698391781802364888345260991596870606054419470580329190896488722188282073346309395546368 (-505523703793946141703/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_1 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2732866753868345071134482011693883072112812956753043845296950837495035534390636099302904209245531423413168624496709963284601108204154963224942919377649835961306084677439035533920407993092915859345104502873034229526460005232987900193905776925986946 (-1016906774285231923953/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_2 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 1799547690954466376665390652101703173389031727647911095354599106297014712576941351254524921160049321770375611746730777370120631728140217762940835332320572079812264431908420864337456113540081420839474397160233118001868966886612588606320159557927042 (-25281772987073828721/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_3 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2288543273523288320032793197820897494441530940181569732509974091571526654642109416035845143268608040655912279205885080468879573383474114386126428999550331248523903365262163610122267952641962941535805786899771773920483653014151467218458186178003074 (-2035926596517124362597/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_4 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2432614060363698206440204386790177174399907413263492719824916796348854446921225737848810531055171372557396584616338188597909049639173935083533042884641204078598589768122467487749132871175561551774999291355151383595283657259648096719602346435018882 (-404570273162654412153/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_5 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 3372899817872573589653559599615462993052854259685075005844072572287890219627855387030727688223781976155214490816590002056351422300750794928016145549950902908115759945601120869611776075259733122585878312174704121170274674047690448825714052288594050 (-1942397649082228497/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_6 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2716775897352276053614384474074818079183063202182254846522866560975773849821453447429324837614535363069620995233472656219187805476593199304950434916252801835827593018077419524980277220226297734505319876922078459430362199048096362277766599603187842 (-201237677878642113/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_7 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 686346305951934549249260030530745472599351932610012563783394062347432436067186316725861925373735192218547157104582250643629674527867426110376826224088673266252826951039708155818331488295149018869601347509315552806194144707872006824207890937774336 (-99859118032146631497/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_8 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 3296236535919704299934931342209460596440583620493048368097350712382033283523355968925461613046442869744013636275425991739216224398337994284317993203656773784041620686401243457492932832687949474268924724941434253144444105929108752714798958943862914 (-968422066302234132861/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_9 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 3273856491540724258007902027057916890322686946239938422603522465155215191151776531444347915456059519419636170315176770787071820940956986967301363714698844546008691064856498299007804036167771134164830333163065077799242829796727187200251763160273026 (-188536020692837879007/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_10 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2578204086570618774176352744961458409711463079073872811482234186384963205603730640231725603039808840475781932737576986738263305484304709485231303928355615128604404682251843500409591521598085682365157368451466966056543219518907100217214614410027138 (-247896702190647767301/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_11 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 3416669888815772020043942584000026291992242204199024571345685782151805000604193344005374486946281781573837362519324082282410568668863993043659007717888102173798526369394280682566446876813980799466009650081809315868218330223500133501340077194096770 (-1967604150867405297/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_12 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 2842987136848296977111157199077842052890685700055176114035055870373149817170402105589723883192151479605337847390218025970541399358109515446378259360306133313438777646899865080255655890012993289283328939703543783100543055697734986897455965617172610 (-2003006040932593761/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_0_13 : ReplayLeaf 64 4 := (decodeReplayLeaf 16 3281560757091563322645560722214310196154616813553200844970968429405509385048065150578050333117176706284765851722745080904207621997194095319237301902472238086405272193280955742185416657326691765741516470344604267722850119229652030476049557059543170 (-236224621778751783267/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p62_0 : ChartTree 64 4 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_adv320B1Span3p62_0_0)
            (.leaf leaf_adv320B1Span3p62_0_1))
          (.split 2 false
            (.leaf leaf_adv320B1Span3p62_0_2)
            (.leaf leaf_adv320B1Span3p62_0_3)))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p62_0_4)
          (.split 2 false
            (.leaf leaf_adv320B1Span3p62_0_5)
            (.leaf leaf_adv320B1Span3p62_0_6))))
      (.split 0 false
        (.split 1 true
          (.split 1 false
            (.leaf leaf_adv320B1Span3p62_0_7)
            (.leaf leaf_adv320B1Span3p62_0_8))
          (.leaf leaf_adv320B1Span3p62_0_9))
        (.leaf leaf_adv320B1Span3p62_0_10)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B1Span3p62_0_11)
        (.leaf leaf_adv320B1Span3p62_0_12))
      (.leaf leaf_adv320B1Span3p62_0_13))

private theorem support_adv320B1Span3p62_0 : ∀ j, ((model_adv320B1Span3p62_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p62_0_0_valid : leaf_adv320B1Span3p62_0_0.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p62_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_1_valid : leaf_adv320B1Span3p62_0_1.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p62_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_2_valid : leaf_adv320B1Span3p62_0_2.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p62_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_3_valid : leaf_adv320B1Span3p62_0_3.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span3p62_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_4_valid : leaf_adv320B1Span3p62_0_4.Valid model_adv320B1Span3p62_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p62_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_5_valid : leaf_adv320B1Span3p62_0_5.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B1Span3p62_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_6_valid : leaf_adv320B1Span3p62_0_6.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 2 false true) leaf_adv320B1Span3p62_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_7_valid : leaf_adv320B1Span3p62_0_7.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p62_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_8_valid : leaf_adv320B1Span3p62_0_8.Valid model_adv320B1Span3p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p62_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_9_valid : leaf_adv320B1Span3p62_0_9.Valid model_adv320B1Span3p62_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p62_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_10_valid : leaf_adv320B1Span3p62_0_10.Valid model_adv320B1Span3p62_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p62_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_11_valid : leaf_adv320B1Span3p62_0_11.Valid model_adv320B1Span3p62_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p62_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_12_valid : leaf_adv320B1Span3p62_0_12.Valid model_adv320B1Span3p62_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p62_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_0_13_valid : leaf_adv320B1Span3p62_0_13.Valid model_adv320B1Span3p62_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span3p62_0_13 (by decide +kernel)

private theorem valid_adv320B1Span3p62_0 : tree_adv320B1Span3p62_0.Valid model_adv320B1Span3p62_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p62_0_0_valid,leaf_adv320B1Span3p62_0_1_valid⟩,⟨leaf_adv320B1Span3p62_0_2_valid,leaf_adv320B1Span3p62_0_3_valid⟩⟩,⟨leaf_adv320B1Span3p62_0_4_valid,⟨leaf_adv320B1Span3p62_0_5_valid,leaf_adv320B1Span3p62_0_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p62_0_7_valid,leaf_adv320B1Span3p62_0_8_valid⟩,leaf_adv320B1Span3p62_0_9_valid⟩,leaf_adv320B1Span3p62_0_10_valid⟩⟩,⟨⟨leaf_adv320B1Span3p62_0_11_valid,leaf_adv320B1Span3p62_0_12_valid⟩,leaf_adv320B1Span3p62_0_13_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p62_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p62_0.orders model_adv320B1Span3p62_0.signs := by
    simpa only [model_adv320B1Span3p62_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p62_0.orders model_adv320B1Span3p62_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p62_0.orders model_adv320B1Span3p62_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p62_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p62_0_0_valid
    · exact cap_adv320B1Span3p62_0_1_valid
    · exact cap_adv320B1Span3p62_0_2_valid
    · exact cap_adv320B1Span3p62_0_3_valid
  have hExtra : model_adv320B1Span3p62_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p62_0.extra.bound := by
    simp only [model_adv320B1Span3p62_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p62_0.signs i (model_adv320B1Span3p62_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p62_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p62_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p62_0 valid_adv320B1Span3p62_0
private def cap_adv320B1Span3p62_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_1_1_valid : cap_adv320B1Span3p62_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p62_1 : ChartReplay 128 11 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 111716748745597048957669297728073927316135726566409395913497540914649240687317152686510255109954694645973918053170455315043063040660302137393738626055236946828426505405774118804911566652195718884288054196099842390990320437385954483667733420557732012719408114128969391385812717809851624 j.val
  caps := ![cap_adv320B1Span3p62_0_0,cap_adv320B1Span3p62_1_1,cap_adv320B1Span3p62_0_1,cap_adv320B1Span3p62_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p62_1_0 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3524113819361932992042139468553209447428011618113080411938977121014433780779792640253717241602657323579371121434164653673611240228141850571132986169679654503071964429250340822478574840980453783124079347380953512249271560543112936038259892594704514 (-1020079558208371531257/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_1_1 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 1102213044921285049943812801576836549968335295169107064189374763257879010465708947907850397217954571771196736246145572135595833866120620987831087678374085469890442271408119111790293352353348610341445536119875219261377758560084522311187400978890882 (-1001402926697335568481/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_1_2 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3130724071450153286184981094500690371037510004147164676429132221407223384756480087179393666350207307650786559169339849224477523806394466111602842941503199572859066385601400173057089563715860890364178654530998451539107516112741568087584970982134019 (-1973607723730298507361/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p62_1 : ChartTree 11 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B1Span3p62_1_0)
      (.leaf leaf_adv320B1Span3p62_1_1))
    (.leaf leaf_adv320B1Span3p62_1_2)

private theorem support_adv320B1Span3p62_1 : ∀ j, ((model_adv320B1Span3p62_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p62_1_0_valid : leaf_adv320B1Span3p62_1_0.Valid model_adv320B1Span3p62_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p62_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_1_1_valid : leaf_adv320B1Span3p62_1_1.Valid model_adv320B1Span3p62_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p62_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_1_2_valid : leaf_adv320B1Span3p62_1_2.Valid model_adv320B1Span3p62_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p62_1_2 (by decide +kernel)

private theorem valid_adv320B1Span3p62_1 : tree_adv320B1Span3p62_1.Valid model_adv320B1Span3p62_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p62_1_0_valid,leaf_adv320B1Span3p62_1_1_valid⟩,leaf_adv320B1Span3p62_1_2_valid⟩

theorem middlePrimal_replay_adv320B1Span3p62_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p62_1.orders model_adv320B1Span3p62_1.signs := by
    simpa only [model_adv320B1Span3p62_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p62_1.orders model_adv320B1Span3p62_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p62_1.orders model_adv320B1Span3p62_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p62_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p62_0_0_valid
    · exact cap_adv320B1Span3p62_1_1_valid
    · exact cap_adv320B1Span3p62_0_1_valid
    · exact cap_adv320B1Span3p62_0_3_valid
  have hExtra : model_adv320B1Span3p62_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p62_1.extra.bound := by
    simp only [model_adv320B1Span3p62_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p62_1.signs i (model_adv320B1Span3p62_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p62_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p62_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p62_1 valid_adv320B1Span3p62_1
private def model_adv320B1Span3p62_2 : ChartReplay 128 10 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1426547668353976381987023689775509819873519453663649478516263684213457234796589787287259403543342844230833964532994080234563906286479775548423244907460272258688424218751785819405540105896933371452257642904430424364300869296740216031018191984256101631767893446 j.val
  caps := ![cap_adv320B1Span3p62_0_0,cap_adv320B1Span3p62_0_1,cap_adv320B1Span3p62_0_3,cap_adv320B1Span3p62_1_1]
  extra := asRow 0 0

private def leaf_adv320B1Span3p62_2_0 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3525412467266598517013683320297474222873145324836204533551813322674856290034856499624729704298784061981446414873414878621422975530045516842840634601456521211210866024114550520216761011402876722799288886744899057848406033420748948791087848864673922 (-20410333550377839/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_2_1 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 1720108014492107214432036104934853466109488252699022260268777171841574444696147320759220519251102882102737737659204843577843717830790863243710358197947028239503993790848419031492500469016825894266841660660836140892477498947164564013885645423259778 (-1977424923598228990839/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_2_2 : ReplayLeaf 10 4 := (decodeReplayLeaf 16 3258301993435600029771387218908138607084136914060194355632016856320195456182852620918320017444519550934940520828641976286594219412817288738501470581080302724148648844356990683610105638671287676045478711719568221146245162523670450344146116238606594 (-388674022824940951809/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p62_2 : ChartTree 10 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B1Span3p62_2_0)
      (.leaf leaf_adv320B1Span3p62_2_1))
    (.leaf leaf_adv320B1Span3p62_2_2)

private theorem support_adv320B1Span3p62_2 : ∀ j, ((model_adv320B1Span3p62_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p62_2_0_valid : leaf_adv320B1Span3p62_2_0.Valid model_adv320B1Span3p62_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p62_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_2_1_valid : leaf_adv320B1Span3p62_2_1.Valid model_adv320B1Span3p62_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p62_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_2_2_valid : leaf_adv320B1Span3p62_2_2.Valid model_adv320B1Span3p62_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p62_2_2 (by decide +kernel)

private theorem valid_adv320B1Span3p62_2 : tree_adv320B1Span3p62_2.Valid model_adv320B1Span3p62_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p62_2_0_valid,leaf_adv320B1Span3p62_2_1_valid⟩,leaf_adv320B1Span3p62_2_2_valid⟩

theorem middlePrimal_replay_adv320B1Span3p62_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p62_2.orders model_adv320B1Span3p62_2.signs := by
    simpa only [model_adv320B1Span3p62_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p62_2.orders model_adv320B1Span3p62_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p62_2.orders model_adv320B1Span3p62_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p62_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p62_0_0_valid
    · exact cap_adv320B1Span3p62_0_1_valid
    · exact cap_adv320B1Span3p62_0_3_valid
    · exact cap_adv320B1Span3p62_1_1_valid
  have hExtra : model_adv320B1Span3p62_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p62_2.extra.bound := by
    simp only [model_adv320B1Span3p62_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p62_2.signs i (model_adv320B1Span3p62_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p62_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p62_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p62_2 valid_adv320B1Span3p62_2
private def cap_adv320B1Span3p62_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_3_3_valid : cap_adv320B1Span3p62_3_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_3_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p62_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_3_4_valid : cap_adv320B1Span3p62_3_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_3_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p62_3_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p62_3_7_valid : cap_adv320B1Span3p62_3_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p62_3_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p62_3 : ChartReplay 128 47 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 34243250107908315785425356708223122944147503541706608476811196668626985229548484940986168489019651665205617747583157518379561894802657941694474468642806537456724562655043074332675930477743908582720138775320905271475359172370102799274499065568409452863886070361215482582000017794665979389767163714032890905272546960763972530467739526909519058049114308283922056505092495330220892213621571897971652914144439933992500155158664755705730227021662457656443557712415927229447241858892152978146292718085589550683668403081413442335403182067352856218292276380853471533842195713685529272740743973417450056005861406654087096463695904814122708487713702648738859878019821940267951414801171492482179106305730766469638334091074470535886995506990833410637698259830994576204130391062138883830233399520514528128581452427795987248841445267294335229483427023364642284653208708344702205432022196293877629217733290515369014581057856658752742521015968221104361569012931091669095500434234689402628131732779525537502204703163533289843140644848194596536175237109149923045696213351742959049965417574638153338950970639591262263741016851688095978668585104204260892650656835226230166935231236769459949050702049004940446855138069190749543107804134412 j.val
  caps := ![cap_adv320B1Span3p62_0_0,cap_adv320B1Span3p62_0_1,cap_adv320B1Span3p62_0_2,cap_adv320B1Span3p62_3_3,cap_adv320B1Span3p62_3_4,cap_adv320B1Span3p62_0_3,cap_adv320B1Span3p62_1_1,cap_adv320B1Span3p62_3_7]
  extra := asRow 0 0

private def leaf_adv320B1Span3p62_3_0 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 542771713154283606595700672317638680735905749422638647905271992644720546332700302841775533789772588954124831560816978236724365651985858763363063235598252650421593684225418426013169324407251419532849982396543272438827182052182774346783415630790912 (-3230779370182353237/800000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_1 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 858678742652027545791149977228229057426248071500021960698930234752469576550059085024436449262861121129807203213528587457540875729349104754371238084467354765016226544582934135401011231776779717048944706113661430531223938235097698964763283186331905 (-1020847236096765493617/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_2 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2613352284617446557905370165028556590380987391060476147864387142884847822875746725659267061380748528966855465396817266286518620935630640602992344948339349141544368267543697887731610262191247878158897047275700422934888031643088998247506674159779970 (-246606523456108343067/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_3 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 1150480899974911164730691397840867687891434724412000320480813350328411233275587306751941639770353950751085192959582703846585338729027521793416797480803153448426024174959415614567897704541491430675132199189088626165096328643008371133834944575107200 (-50704589574595527069/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_4 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 2669743891051762358084411535635216262804591182978393461259445199343339669963835328218844369554298830764586857274556823995202288633510241953774391191100729293697213407380413191864158834171286727429752442780240141415283040871754965021949693414539394 (-974896108446682832007/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_5 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3500164655742851793334244707610695176181698304100319670285478077377797879153631174125930273786179641106455367887482923641707590184287368273881282402312302176879400153038110544252278041781307176384181771493350274789245806269068372668933983403049090 (-2015687378047804947/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_6 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3444758378675650367925684780366582007769032087141344924009139614575780158160746375663154795183642705765091306938535112757382209197610698941313650518207590146265887786007176243428076763881221179975413319258602902349577940710930092349722798450483330 (-19837798024728999/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_7 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3067400595168093829791338766785056147339782209121083543947855158193964193238506312826273348706837775791366547296424421967676745861291034359090701433522571915834861451889578513020701021825559034939033816639630918750501086255076416822363626435907846 (-2009728152993341687037/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p62_3_8 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 3336021764972109494245625463904143117814966618688635991879724298665185710568506596036228320993927327620317948699527970002505534868580158826842062052640067543629449662215117405027402319012715990622091033086207297053364568299754646009130921043407110 (-1921160232315661243089/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p62_3 : ChartTree 47 8 :=
  .split 1 false
    (.split 0 true
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B1Span3p62_3_0)
            (.leaf leaf_adv320B1Span3p62_3_1))
          (.leaf leaf_adv320B1Span3p62_3_2))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p62_3_3)
          (.leaf leaf_adv320B1Span3p62_3_4)))
      (.leaf leaf_adv320B1Span3p62_3_5))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B1Span3p62_3_6)
        (.leaf leaf_adv320B1Span3p62_3_7))
      (.leaf leaf_adv320B1Span3p62_3_8))

private theorem support_adv320B1Span3p62_3 : ∀ j, ((model_adv320B1Span3p62_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p62_3_0_valid : leaf_adv320B1Span3p62_3_0.Valid model_adv320B1Span3p62_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p62_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_1_valid : leaf_adv320B1Span3p62_3_1.Valid model_adv320B1Span3p62_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p62_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_2_valid : leaf_adv320B1Span3p62_3_2.Valid model_adv320B1Span3p62_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p62_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_3_valid : leaf_adv320B1Span3p62_3_3.Valid model_adv320B1Span3p62_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_adv320B1Span3p62_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_4_valid : leaf_adv320B1Span3p62_3_4.Valid model_adv320B1Span3p62_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_adv320B1Span3p62_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_5_valid : leaf_adv320B1Span3p62_3_5.Valid model_adv320B1Span3p62_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p62_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_6_valid : leaf_adv320B1Span3p62_3_6.Valid model_adv320B1Span3p62_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B1Span3p62_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_7_valid : leaf_adv320B1Span3p62_3_7.Valid model_adv320B1Span3p62_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p62_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p62_3_8_valid : leaf_adv320B1Span3p62_3_8.Valid model_adv320B1Span3p62_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p62_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p62_3_8 (by decide +kernel)

private theorem valid_adv320B1Span3p62_3 : tree_adv320B1Span3p62_3.Valid model_adv320B1Span3p62_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B1Span3p62_3_0_valid,leaf_adv320B1Span3p62_3_1_valid⟩,leaf_adv320B1Span3p62_3_2_valid⟩,⟨leaf_adv320B1Span3p62_3_3_valid,leaf_adv320B1Span3p62_3_4_valid⟩⟩,leaf_adv320B1Span3p62_3_5_valid⟩,⟨⟨leaf_adv320B1Span3p62_3_6_valid,leaf_adv320B1Span3p62_3_7_valid⟩,leaf_adv320B1Span3p62_3_8_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p62_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p62_3.orders model_adv320B1Span3p62_3.signs := by
    simpa only [model_adv320B1Span3p62_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p62_3.orders model_adv320B1Span3p62_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p62_3.orders model_adv320B1Span3p62_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p62_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p62_0_0_valid
    · exact cap_adv320B1Span3p62_0_1_valid
    · exact cap_adv320B1Span3p62_0_2_valid
    · exact cap_adv320B1Span3p62_3_3_valid
    · exact cap_adv320B1Span3p62_3_4_valid
    · exact cap_adv320B1Span3p62_0_3_valid
    · exact cap_adv320B1Span3p62_1_1_valid
    · exact cap_adv320B1Span3p62_3_7_valid
  have hExtra : model_adv320B1Span3p62_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p62_3.extra.bound := by
    simp only [model_adv320B1Span3p62_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p62_3.signs i (model_adv320B1Span3p62_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p62_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p62_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p62_3 valid_adv320B1Span3p62_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p62_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p62_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p62_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p62_3 p ha hb X h

#print axioms solution
