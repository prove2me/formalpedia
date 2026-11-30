-- Prove2me | solution 1 for Hlawka330.advB0Span2p58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:14:34.06124+00:00
-- url     : https://prove2.me/submissions/5a1db2d1-e82e-44b2-b1e7-c5a96621a880

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p58_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_0_valid : cap_adv330B0Span2p58_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_1_valid : cap_adv330B0Span2p58_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_2_valid : cap_adv330B0Span2p58_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_3_valid : cap_adv330B0Span2p58_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_4_valid : cap_adv330B0Span2p58_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_5_valid : cap_adv330B0Span2p58_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p58_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p58_0_6_valid : cap_adv330B0Span2p58_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p58_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p58_0 : ChartReplay 64 54 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 714813240674409840388068099870725701780813674865550285904166313222362797545988743797013952424123723960021695472399177228399373164149879295337355758794202518775358085294878782058152048821323976663749547784619954403417819889175660257408783513847167689755584687553508146388876700398703918532366094428362748556552494894945749360556610234633270369664928785308054600992382540090894110883465833000239370856553490926135415431932417453514915955091193430660505514858746712277842218035167744423545914791791965048437993942674255762563376424496688294477647216430360042747943908932723245454980716930731139524224116351995300354571259723586706877308631355634020322033289500298957427701494413311929845563707842153776683225846799961959768456379171331961467706256874124440898474473204193508739529012954684730750483565538074865135327943441965135364898153569268429667098842560074472300323183084116912415694810534479345204519483213284406717958104356300201924248737921379166007176968079603307207337313329072527299453203077763038377367321001058960798194591986685588230686602915355093676776939736984503745849566005953371982870497589094661458625683466700268492735427323427514822757926589626981961816472621893375642228507725541591807172286626345577104241959956754817235758750093164675185174206246905135158047705048786571020077007040982597729561621756140208492531357850786372798400497862228748944737652787083859777982843851340 j.val
  caps := ![cap_adv330B0Span2p58_0_0,cap_adv330B0Span2p58_0_1,cap_adv330B0Span2p58_0_2,cap_adv330B0Span2p58_0_3,cap_adv330B0Span2p58_0_4,cap_adv330B0Span2p58_0_5,cap_adv330B0Span2p58_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p58_0_0 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2243567125469543022070973835281034635331467523334445445520735150909050663796202868445396895194704889764270274110990102275058350064429583089487821251653461715798542562093076246319134254827163607488812602228374441702676225251103141391316981295100160 (-1036116572019430195809/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_1 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1890571818288179536862071589165350705932301430461766469316901547046540018087265279785841170343244413553919984476953155361043601627452271381254023260076612259345168443191736145675024788706421794410831429428965375386820678271644062280157248403648641 (-10310514421556499063/2500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_2 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2024796005518805385368226454513699570904885490283657736397370001133642336342076420211854719975019647357922869146411777144114328028554335798346572190577537136160854461367182797193138999673908767309002990199484007727358174665248000999248521337655425 (-2092424671706244180537/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_3 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1654067009765472601087973777250926747915311484010462893368443472639667429566551658111979201925682502879655460371716044689905373250825887775275251594987934099692207805782206208809060191764501241956431727967887054835459068802047931125033407435808898 (-1044587296471848485229/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_4 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2245653901423857548781651171104719168876359538245963198893266425417229172486265870396597169089367383811657950546914533921414367931781438373330415831860610744160846413558868802226137590252022553368213700858786958757801008147168435960317389364691202 (-1026298783457925480783/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_5 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1258721658245800572805779091420813660570164702794040776669771739980440965877434388692588686363543723249258942162108999119184496812485275712126036319947493264260759173113987977416271063053814369445086504792000010452174464184719640565040941612728577 (-1035904448285230931259/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_6 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1607324463013366850368709345696640886507912246346715206121565593212130581904876304744178753409962425007841190892528377549839073760573720171769179940838504122116848513751821768022527730976596847877889737906887524285826225163351092547489069960564993 (-2092742257997739172257/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_7 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2025842154470688419099786656980106697225488773662365655432913114338470544025693801026683220754616556273657822570685019810391946160215664334064974014614686339249996621981754687304686591455452852570753875864812167174352549154664896971093364636676226 (-25010566182298236273/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_8 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1786665972665809214233637477222230404063453504553995078951022896831903959357631714808387940482407447024196324310890099487662719876701179285383019763270441636411690970628387533381919478198950030069631732329095871512086738752822246632473335282405634 (-2097203923533324433443/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_9 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2225426714064098727832016125365989745053521964449722743157618515293540356606175582666132048662688801553118182559005719722902850930584720358536090335474568671279034791020457660793412054039718367272826963705801775527515778973799651087099532458401922 (-208952424140129035767/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_10 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1944935983677860722914673564379654146152952359975843417968010425197106516086107161400124188521539087597539623953396750887421759004138115450824319694312076307986029919342183650276832036583932892257462966310549757887154729882767621696000624608432258 (-2067785265294384979347/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_11 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2033705723053838916965343023311933691482789478021662134329403912734669511647905874974042089189766576041861278939198086109817138567497909986495088355987441691858129880562396693836933668751975043007193615617429445586554554000676345512509355623657602 (-1044641757176655021297/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p58_0_12 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3470498685577900555935785814302650613243557820972068542877737649498899740337263914513361950700413130970239244574076627671011522153937765645728429549856202549293156325840790829972573522067149911646698322156332689918983245008232597037108248132673666 (-1998603262828581129/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p58_0 : ChartTree 54 7 :=
  .split 2 false
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv330B0Span2p58_0_0)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p58_0_1)
          (.leaf leaf_adv330B0Span2p58_0_2)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p58_0_3)
          (.leaf leaf_adv330B0Span2p58_0_4))
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_adv330B0Span2p58_0_5)
              (.leaf leaf_adv330B0Span2p58_0_6))
            (.leaf leaf_adv330B0Span2p58_0_7))
          (.leaf leaf_adv330B0Span2p58_0_8))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p58_0_9)
        (.split 0 false
          (.leaf leaf_adv330B0Span2p58_0_10)
          (.leaf leaf_adv330B0Span2p58_0_11)))
      (.leaf leaf_adv330B0Span2p58_0_12))

private theorem support_adv330B0Span2p58_0 : ∀ j, ((model_adv330B0Span2p58_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p58_0_0_valid : leaf_adv330B0Span2p58_0_0.Valid model_adv330B0Span2p58_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p58_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_1_valid : leaf_adv330B0Span2p58_0_1.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p58_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_2_valid : leaf_adv330B0Span2p58_0_2.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p58_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_3_valid : leaf_adv330B0Span2p58_0_3.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p58_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_4_valid : leaf_adv330B0Span2p58_0_4.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p58_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_5_valid : leaf_adv330B0Span2p58_0_5.Valid model_adv330B0Span2p58_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p58_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_6_valid : leaf_adv330B0Span2p58_0_6.Valid model_adv330B0Span2p58_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p58_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_7_valid : leaf_adv330B0Span2p58_0_7.Valid model_adv330B0Span2p58_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p58_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_8_valid : leaf_adv330B0Span2p58_0_8.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p58_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_9_valid : leaf_adv330B0Span2p58_0_9.Valid model_adv330B0Span2p58_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p58_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_10_valid : leaf_adv330B0Span2p58_0_10.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p58_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_11_valid : leaf_adv330B0Span2p58_0_11.Valid model_adv330B0Span2p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p58_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p58_0_12_valid : leaf_adv330B0Span2p58_0_12.Valid model_adv330B0Span2p58_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p58_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv330B0Span2p58_0_12 (by decide +kernel)

private theorem valid_adv330B0Span2p58_0 : tree_adv330B0Span2p58_0.Valid model_adv330B0Span2p58_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p58_0_0_valid,⟨leaf_adv330B0Span2p58_0_1_valid,leaf_adv330B0Span2p58_0_2_valid⟩⟩,⟨⟨leaf_adv330B0Span2p58_0_3_valid,leaf_adv330B0Span2p58_0_4_valid⟩,⟨⟨⟨leaf_adv330B0Span2p58_0_5_valid,leaf_adv330B0Span2p58_0_6_valid⟩,leaf_adv330B0Span2p58_0_7_valid⟩,leaf_adv330B0Span2p58_0_8_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p58_0_9_valid,⟨leaf_adv330B0Span2p58_0_10_valid,leaf_adv330B0Span2p58_0_11_valid⟩⟩,leaf_adv330B0Span2p58_0_12_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p58_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p58_0.orders model_adv330B0Span2p58_0.signs := by
    simpa only [model_adv330B0Span2p58_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p58_0.orders model_adv330B0Span2p58_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p58_0.orders model_adv330B0Span2p58_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p58_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p58_0_0_valid
    · exact cap_adv330B0Span2p58_0_1_valid
    · exact cap_adv330B0Span2p58_0_2_valid
    · exact cap_adv330B0Span2p58_0_3_valid
    · exact cap_adv330B0Span2p58_0_4_valid
    · exact cap_adv330B0Span2p58_0_5_valid
    · exact cap_adv330B0Span2p58_0_6_valid
  have hExtra : model_adv330B0Span2p58_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p58_0.extra.bound := by
    simp only [model_adv330B0Span2p58_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p58_0.signs i (model_adv330B0Span2p58_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p58_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p58_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p58_0 valid_adv330B0Span2p58_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p58_0 p ha hb X h

#print axioms solution
