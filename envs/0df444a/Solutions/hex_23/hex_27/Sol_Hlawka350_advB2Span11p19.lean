-- Prove2me | solution 1 for Hlawka350.advB2Span11p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:37:13.576135+00:00
-- url     : https://prove2.me/submissions/ff9af096-3cc3-4085-9635-d0686dd33c13

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_50_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_0_valid : cap_adv350B2Span11_50_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_50_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_1_valid : cap_adv350B2Span11_50_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_50_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_2_valid : cap_adv350B2Span11_50_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_50_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_3_valid : cap_adv350B2Span11_50_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_3) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_50_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_4_valid : cap_adv350B2Span11_50_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_4) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_50_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_50_5_valid : cap_adv350B2Span11_50_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_50_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_50 : ChartReplay 64 40 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1832985461401350987807586578847242846087869718715354401264310705758192745511302928352898195402604971985343682292048087869529872004452218613310041264693976706016855817686622229147383903625489359555015607817534580081387518187065391695437908174926828143187560243510537662351612549187896322375407878301962551525390367844384620122192350219139296146287248549735105853071030912818301026354077503057996953591239219328677903825354034387255487075137971131954832523729328066754776044866397475979592677160414064702023219739803064389373706324337408413344764943093526017920111769112159394392223243095610681379326845069841317763168192087122248786222947939638543879590386411575798276243802332259143497525802155020137429510501063377558719254853843548867828743657347601493937972069621850440234139001657774033684432173185522720818499943608652054223936993597596736603680100301057887169947532459007460447469675342228952962400281890660633615297577018938466950170965133861608664425628178729149314430052091004591303156550895616517492728929708790875677349544060 j.val
  caps := ![cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_1,cap_adv350B2Span11_50_2,cap_adv350B2Span11_50_3,cap_adv350B2Span11_50_4,cap_adv350B2Span11_50_5]
  extra := asRow 0 0

private def leaf_adv350B2Span11_50_0 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4189338615846649301903500677318743532294106024469538343461383167140782469007761901819938371666933060079234433160807108049704033299395319116336244246888114625004206074932120314489179296439149481188964452754344124752147953779468003725037963734548736 (-48251426993793057/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_1 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4055784043127900043080274309291954604584575205062253504201231132547259708972883914399910042386159731640356914544456334528197699875556638869126306480924040839586250129946630180202964169057841185836509084133702262146911276484842699224161902071402626 (-1167829746472031193/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_2 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4145424505372928264825515766792436654178299887024425693968622684098419845122885645317318090815360078730137498619943522437676485612322358340751615833775840815535779279132683251559228370206810086152632811001848074250975017865193850185805680795844867 (-119364097936794261/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_3 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4123582929206334237999721319624509128947888403865408075005579430116323255051033874319694377745998482473367047865429795819794519576915432149047693100425381086768261323692971458513897134748272020288428217489781544593895599396622536794745541712806404 (-1187351869517921067/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_4 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4099244963042567611934585847773764565212225185593674771125360209382014804079996862534177775326158138252118205840075999167658173465370558424741485647929873079173992017456056871544673562367200183238061779236033729931303917765581423792957187582034437 (-1196745618592054691997/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_5 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 1769561343533560373769297242844559943734951206228909570061364529843297980612903544392520847839717201924148054103822846227847088162197705105382342397186680674455426551832908920795902248124071099906274307487190407806593109224051434885605050818626053 (-288985946787006364629/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_6 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 4042816916951253953051685513745721142774294964210071883096291505836281752611957511284636796237125105942852049199014305178270140387519824665895169496498736483982763450106775203432734259827318427053542075150157012949429426379582720994493875804311685 (-1164095972825132487/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_7 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 3830910752281548488546150308671518494948331196817241636905975085786420034507142459953479649724027521282603607055875987970221685656118009740507822379639617602513630250271832020258672766587467268919132802972146690740335244688516990327282040804978823 (-2269489077499442615337/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_50_8 : ReplayLeaf 40 6 := (decodeReplayLeaf 16 2936728792626585212919247311984750319619984198758564304670207308343758059458873109016021213127594316668871819035808816732969431132112337743890411913802382982133973232861968912714937067599255653532462503542478086484343113969199234334307357819036165 (-2426697597746888185443/500000000000000000000:ℚ) true)

private def tree_adv350B2Span11_50 : ChartTree 40 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_50_0)
          (.leaf leaf_adv350B2Span11_50_1))
        (.leaf leaf_adv350B2Span11_50_2))
      (.split 1 true
        (.leaf leaf_adv350B2Span11_50_3)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_50_4)
          (.leaf leaf_adv350B2Span11_50_5))))
    (.split 1 false
      (.leaf leaf_adv350B2Span11_50_6)
      (.split 1 true
        (.leaf leaf_adv350B2Span11_50_7)
        (.leaf leaf_adv350B2Span11_50_8)))

private theorem support_adv350B2Span11_50 : ∀ j, ((model_adv350B2Span11_50.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_50_0_valid : leaf_adv350B2Span11_50_0.Valid model_adv350B2Span11_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B2Span11_50_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_1_valid : leaf_adv350B2Span11_50_1.Valid model_adv350B2Span11_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_50_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_2_valid : leaf_adv350B2Span11_50_2.Valid model_adv350B2Span11_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_50_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_3_valid : leaf_adv350B2Span11_50_3.Valid model_adv350B2Span11_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_50_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_4_valid : leaf_adv350B2Span11_50_4.Valid model_adv350B2Span11_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_50_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_5_valid : leaf_adv350B2Span11_50_5.Valid model_adv350B2Span11_50 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_50_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_6_valid : leaf_adv350B2Span11_50_6.Valid model_adv350B2Span11_50 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv350B2Span11_50_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_7_valid : leaf_adv350B2Span11_50_7.Valid model_adv350B2Span11_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_50_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_50_8_valid : leaf_adv350B2Span11_50_8.Valid model_adv350B2Span11_50 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv350B2Span11_50_8 (by decide +kernel)

private theorem valid_adv350B2Span11_50 : tree_adv350B2Span11_50.Valid model_adv350B2Span11_50 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_50_0_valid,leaf_adv350B2Span11_50_1_valid⟩,leaf_adv350B2Span11_50_2_valid⟩,⟨leaf_adv350B2Span11_50_3_valid,⟨leaf_adv350B2Span11_50_4_valid,leaf_adv350B2Span11_50_5_valid⟩⟩⟩,⟨leaf_adv350B2Span11_50_6_valid,⟨leaf_adv350B2Span11_50_7_valid,leaf_adv350B2Span11_50_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_50 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_50.orders model_adv350B2Span11_50.signs := by
    simpa only [model_adv350B2Span11_50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_50.orders model_adv350B2Span11_50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_50.orders model_adv350B2Span11_50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_50.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_1_valid
    · exact cap_adv350B2Span11_50_2_valid
    · exact cap_adv350B2Span11_50_3_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_50_5_valid
  have hExtra : model_adv350B2Span11_50.extra.eval (chartPoint p X)≤model_adv350B2Span11_50.extra.bound := by
    simp only [model_adv350B2Span11_50,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_50.signs i (model_adv350B2Span11_50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_50 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_50 valid_adv350B2Span11_50
private def cap_adv350B2Span11_51_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_51_0_valid : cap_adv350B2Span11_51_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_51_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_51_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_51_3_valid : cap_adv350B2Span11_51_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_51_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_51 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 5580048303815131979105940525442634163082406568409197416717085892168302755123378139865480888047110353441400269693384316477618998538659296067399276674477675974681208234826344401431659073540085787933614580423284975596999098515840711912902483262326306375665710161046746958707381111827843748519208259863776146142645303073278335438028703980311842154771066163511178115906008991177703604980115746064800381211533920791235410910675218926355646621674415335926193430509449938823 j.val
  caps := ![cap_adv350B2Span11_51_0,cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_4,cap_adv350B2Span11_51_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_51_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4206129197127268138317538445316972602944238913490033059079337313580756912967636019337687578538408136685245947166931453358901134083874165659660031233661891137558475209290950652495789494454098240608728371488715828680750677246037722878246681023742208 (-37847511981049551/7812500000000000:ℚ) true)
private def leaf_adv350B2Span11_51_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4030535892994046530281454515495056616854021118374721749074184142344307322022067969620731037728151388990204686253699914476123217683900114212964354560140389192297534586351351640174542948753011973823452249319891158615436514415194979566345462120935554 (-58027986667470777/12500000000000000:ℚ) true)
private def leaf_adv350B2Span11_51_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3871548132740930287839908506795489509677780410513186775393894383082012345650588352746574798711011631498702294677466423202691292488478320444089527056501985407944455153405037022875436504764947439698848608949955716259020369692374540499193924377505922 (-1114780527065935647/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_51 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B2Span11_51_0)
      (.leaf leaf_adv350B2Span11_51_1))
    (.leaf leaf_adv350B2Span11_51_2)

private theorem support_adv350B2Span11_51 : ∀ j, ((model_adv350B2Span11_51.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_51_0_valid : leaf_adv350B2Span11_51_0.Valid model_adv350B2Span11_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_51_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_51_1_valid : leaf_adv350B2Span11_51_1.Valid model_adv350B2Span11_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_51_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_51_2_valid : leaf_adv350B2Span11_51_2.Valid model_adv350B2Span11_51 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_51) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_51_2 (by decide +kernel)

private theorem valid_adv350B2Span11_51 : tree_adv350B2Span11_51.Valid model_adv350B2Span11_51 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_51_0_valid,leaf_adv350B2Span11_51_1_valid⟩,leaf_adv350B2Span11_51_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_51 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_51.orders model_adv350B2Span11_51.signs := by
    simpa only [model_adv350B2Span11_51,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_51.orders model_adv350B2Span11_51.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_51.orders model_adv350B2Span11_51.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_51.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_51_0_valid
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_51_3_valid
  have hExtra : model_adv350B2Span11_51.extra.eval (chartPoint p X)≤model_adv350B2Span11_51.extra.bound := by
    simp only [model_adv350B2Span11_51,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_51.signs i (model_adv350B2Span11_51.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_51 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_51,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_51 valid_adv350B2Span11_51
private def model_adv350B2Span11_52 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 469537469070999542534378500059060205529466979915625879546525743216906533650709568061778138529823115887315969446280891287968225159054489735570585649740969833003108642091352922708785660656745224681988764296114489434111972692580353044650875361988894657100611577504748591821795744821432467003130404416485668684807446898113756193360219439638714102903927020414104104521549525272495007606561256867999670799955167709634892985371598407193012102011998634229947054736327578256865560041105283648215877511 j.val
  caps := ![cap_adv350B2Span11_51_0,cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_4,cap_adv350B2Span11_51_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_52_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4218740938972187786976853604362454289508916976380369927317099540985068863235453563490294844881299099123165266987865891236129475480839845807795050907206076182536890754309664037905855706567862057875706419966680544578885843416523112244529593895661824 (-303687958801116278151/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_52_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4053955548545134143028224026031515782845795409164183061871400063026158969105778663017915624456331884558211560596330334737976959574933074580253693525369208752583712690065444528520762489582244335775353163609589371932264999537498726546326253660405890 (-583651620640332321/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_52_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4036565236669527003399053523689475536050459583080548760835002540787883332233380985485147552623682847637426033535017239435756810471745923871896211716036696858184757155666639807044655241705326626895229112995317929652375748886078246956077667244646530 (-581147914006898349/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_52 : ChartTree 19 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B2Span11_52_0)
      (.leaf leaf_adv350B2Span11_52_1))
    (.leaf leaf_adv350B2Span11_52_2)

private theorem support_adv350B2Span11_52 : ∀ j, ((model_adv350B2Span11_52.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_52_0_valid : leaf_adv350B2Span11_52_0.Valid model_adv350B2Span11_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_52_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_52_1_valid : leaf_adv350B2Span11_52_1.Valid model_adv350B2Span11_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_52_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_52_2_valid : leaf_adv350B2Span11_52_2.Valid model_adv350B2Span11_52 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_52) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_52_2 (by decide +kernel)

private theorem valid_adv350B2Span11_52 : tree_adv350B2Span11_52.Valid model_adv350B2Span11_52 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_52_0_valid,leaf_adv350B2Span11_52_1_valid⟩,leaf_adv350B2Span11_52_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_52 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_52.orders model_adv350B2Span11_52.signs := by
    simpa only [model_adv350B2Span11_52,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_52.orders model_adv350B2Span11_52.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_52.orders model_adv350B2Span11_52.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_52.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_51_0_valid
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_51_3_valid
  have hExtra : model_adv350B2Span11_52.extra.eval (chartPoint p X)≤model_adv350B2Span11_52.extra.bound := by
    simp only [model_adv350B2Span11_52,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_52.signs i (model_adv350B2Span11_52.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_52 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_52,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_52 valid_adv350B2Span11_52

private def model_adv350B2Span11_53 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 19362701281584844849054851388612115918360071403743001934277217074977387646746402930803918273356697470855 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_53_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 2342144053900651813146333698308844745722239550548649065465504027173252708917974310596127877596106625042394131167322543850303925404177978182357456636884164072534550065153 (-150694472746435861/31250000000000000:ℚ) true)

private def tree_adv350B2Span11_53 : ChartTree 4 0 :=
  .leaf leaf_adv350B2Span11_53_0

private theorem support_adv350B2Span11_53 : ∀ j, ((model_adv350B2Span11_53.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_53_0_valid : leaf_adv350B2Span11_53_0.Valid model_adv350B2Span11_53 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_53) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_53_0 (by decide +kernel)

private theorem valid_adv350B2Span11_53 : tree_adv350B2Span11_53.Valid model_adv350B2Span11_53 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_53_0_valid

theorem middlePrimal_replay_adv350B2Span11_53 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_53.orders model_adv350B2Span11_53.signs := by
    simpa only [model_adv350B2Span11_53,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_53.orders model_adv350B2Span11_53.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_53.orders model_adv350B2Span11_53.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_53.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_53.extra.eval (chartPoint p X)≤model_adv350B2Span11_53.extra.bound := by
    simp only [model_adv350B2Span11_53,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_53.signs i (model_adv350B2Span11_53.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_53 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_53,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_53 valid_adv350B2Span11_53

private def model_adv350B2Span11_54 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 250257048543478843142980493319564822018183795805385208729271072848820104233084 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_54_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4198648909139352441282412098417121862796673176609112041052168824982052130882080729935144983563087224913342777878018589883763302519315118852558287771380380670258005180021697879402148165003993609121006298560007656908552682416196613230516142118162466 (-1208966506780927317/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_54 : ChartTree 3 0 :=
  .leaf leaf_adv350B2Span11_54_0

private theorem support_adv350B2Span11_54 : ∀ j, ((model_adv350B2Span11_54.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_54_0_valid : leaf_adv350B2Span11_54_0.Valid model_adv350B2Span11_54 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_54) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_54_0 (by decide +kernel)

private theorem valid_adv350B2Span11_54 : tree_adv350B2Span11_54.Valid model_adv350B2Span11_54 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_54_0_valid

theorem middlePrimal_replay_adv350B2Span11_54 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_54.orders model_adv350B2Span11_54.signs := by
    simpa only [model_adv350B2Span11_54,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_54.orders model_adv350B2Span11_54.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_54.orders model_adv350B2Span11_54.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_54.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_54.extra.eval (chartPoint p X)≤model_adv350B2Span11_54.extra.bound := by
    simp only [model_adv350B2Span11_54,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_54.signs i (model_adv350B2Span11_54.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_54 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_54,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_54 valid_adv350B2Span11_54
private def cap_adv350B2Span11_55_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_55_1_valid : cap_adv350B2Span11_55_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_55_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_55 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 4922647759797109453016239219417198063631370296408954068695515645881161983428632496897721024278382763867803518832181185891847287514124794345656467941703107582863218554821072378044497406656834560218440016763160272043596467073903630524640033307591849945590117695468913904102987577479006692764501780635243550477089372613938981277161992056936903110203742644197081823445913436926965649944363769209331236201877336565801337498235202546154296234049701590556280060078758461564 j.val
  caps := ![cap_adv350B2Span11_50_1,cap_adv350B2Span11_55_1,cap_adv350B2Span11_50_3,cap_adv350B2Span11_51_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_55_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4212667602029609297175713771400227981304418700487691942538443236325108919153000302265646467065470897180000724972652904698580556909760112473262583568619873584839704874790289057410276326006337742086679607934337992860581071457745163296765975954886788 (-1213003063956511131/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_55_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4128800207702229460883996657018965351755408377268226836269967479158292628176446308443138314547667687595185140659657442896283764278900548978681693612510441445348557267059174415463607660632853937170426680853172193468652374258887875974874766430306561 (-601680847828088596323/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_55_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3358977342346828539278479280233878472946730804949775598805384788265615829028825732146944074515908148247801738048747243817888860613228725486909103708808443306545147110387125829556477037432679041069249327418428533077513186086982028845503559025688835 (-1211026492014124839/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_55 : ChartTree 18 4 :=
  .split 2 false
    (.leaf leaf_adv350B2Span11_55_0)
    (.split 0 true
      (.leaf leaf_adv350B2Span11_55_1)
      (.leaf leaf_adv350B2Span11_55_2))

private theorem support_adv350B2Span11_55 : ∀ j, ((model_adv350B2Span11_55.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_55_0_valid : leaf_adv350B2Span11_55_0.Valid model_adv350B2Span11_55 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_55) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv350B2Span11_55_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_55_1_valid : leaf_adv350B2Span11_55_1.Valid model_adv350B2Span11_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false) leaf_adv350B2Span11_55_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_55_2_valid : leaf_adv350B2Span11_55_2.Valid model_adv350B2Span11_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv350B2Span11_55_2 (by decide +kernel)

private theorem valid_adv350B2Span11_55 : tree_adv350B2Span11_55.Valid model_adv350B2Span11_55 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B2Span11_55_0_valid,⟨leaf_adv350B2Span11_55_1_valid,leaf_adv350B2Span11_55_2_valid⟩⟩

theorem middlePrimal_replay_adv350B2Span11_55 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_55.orders model_adv350B2Span11_55.signs := by
    simpa only [model_adv350B2Span11_55,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_55.orders model_adv350B2Span11_55.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_55.orders model_adv350B2Span11_55.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_55.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_50_1_valid
    · exact cap_adv350B2Span11_55_1_valid
    · exact cap_adv350B2Span11_50_3_valid
    · exact cap_adv350B2Span11_51_3_valid
  have hExtra : model_adv350B2Span11_55.extra.eval (chartPoint p X)≤model_adv350B2Span11_55.extra.bound := by
    simp only [model_adv350B2Span11_55,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_55.signs i (model_adv350B2Span11_55.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_55 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_55,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_55 valid_adv350B2Span11_55
private def model_adv350B2Span11_56 : ChartReplay 64 22 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 166701843218853036206827853485007313482630411417257800632548059609447717960564587654536355063063748482347548842146696234080535943241299545072727518876034772817530045534753035386430423598774304185397775686063919214917245448648965291627436854876300656564873347849376018494452600032188401580130057592323083515606612973120961823408229964147963954088798807062658906190253784883287203539821465772593828021019779016059339362551693693461710396265619620060633308874296210509519489081398221769282932268695622845227216802904548529971786292084431958120094142145439881148112758409095 j.val
  caps := ![cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_2,cap_adv350B2Span11_50_3,cap_adv350B2Span11_50_4,cap_adv350B2Span11_51_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_56_0 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4224946698513894347516793007798002141972041986209523776698670493170264479939882724974046952901475870417957132188304327022492221522601324274751283175389791083502968526228552487826908595888381791609408437828187443254606260183396934961341064162443520 (-1216538748248252757/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_56_1 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 3908753178817919130423710165866894652247138481570218506600410217779767632375215116551896800209683833143788141019285345818990681085697214401206485930181204864434490242578189932103760038949564250468909423495045418251451672833306925864728755612389506 (-225098679052141809/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_56_2 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4010659505706091952265395160084409660138989642413997825622142515129438156901670441585474537807489366822625676639307383897496935832362140504078896078847184725940474265452097830547142665295453175657635146601402070533044840765406468951374890205237376 (-1154836500838615749/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_56_3 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4181329418870162345821085594175865408195907492405344529386586547399076268400358534188825418153268770313213047304029213980208149717915363633321937606026587029751085591458165242710407881380928735728551648234170939997458362721108321082646206276382852 (-150497436385252641/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_56_4 : ReplayLeaf 22 5 := (decodeReplayLeaf 16 4183106861467426641983370795483465458149094174661648784641731245320050304721965265401051199387313367253664256820036495914986065728390712117813121017252314206686963782172830549753162358217400662917916426246945762604580332487788198924564660242186374 (-1204491287850657417/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_56 : ChartTree 22 5 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B2Span11_56_0)
          (.leaf leaf_adv350B2Span11_56_1))
        (.leaf leaf_adv350B2Span11_56_2))
      (.leaf leaf_adv350B2Span11_56_3))
    (.leaf leaf_adv350B2Span11_56_4)

private theorem support_adv350B2Span11_56 : ∀ j, ((model_adv350B2Span11_56.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_56_0_valid : leaf_adv350B2Span11_56_0.Valid model_adv350B2Span11_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B2Span11_56_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_56_1_valid : leaf_adv350B2Span11_56_1.Valid model_adv350B2Span11_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_56_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_56_2_valid : leaf_adv350B2Span11_56_2.Valid model_adv350B2Span11_56 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_56_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_56_3_valid : leaf_adv350B2Span11_56_3.Valid model_adv350B2Span11_56 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_56) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_56_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_56_4_valid : leaf_adv350B2Span11_56_4.Valid model_adv350B2Span11_56 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_56) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_56_4 (by decide +kernel)

private theorem valid_adv350B2Span11_56 : tree_adv350B2Span11_56.Valid model_adv350B2Span11_56 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_56_0_valid,leaf_adv350B2Span11_56_1_valid⟩,leaf_adv350B2Span11_56_2_valid⟩,leaf_adv350B2Span11_56_3_valid⟩,leaf_adv350B2Span11_56_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_56 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_56.orders model_adv350B2Span11_56.signs := by
    simpa only [model_adv350B2Span11_56,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_56.orders model_adv350B2Span11_56.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_56.orders model_adv350B2Span11_56.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_56.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_2_valid
    · exact cap_adv350B2Span11_50_3_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_51_3_valid
  have hExtra : model_adv350B2Span11_56.extra.eval (chartPoint p X)≤model_adv350B2Span11_56.extra.bound := by
    simp only [model_adv350B2Span11_56,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_56.signs i (model_adv350B2Span11_56.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_56 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_56,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_56 valid_adv350B2Span11_56

private def model_adv350B2Span11_57 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 806106783330096525114567946100315234734465521438196639691474660519259944867693299286412045575461171639529091799431803499359928444 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_57_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 936248240764807238370687572930027944412675019370114153636298153593673738031509522818956234787300405715245369242557577728499475722443155836345469668884715354470108626703755025046482150531804348818449784132288164484654576477877198882 (-18970357903460379/3906250000000000:ℚ) true)

private def tree_adv350B2Span11_57 : ChartTree 5 0 :=
  .leaf leaf_adv350B2Span11_57_0

private theorem support_adv350B2Span11_57 : ∀ j, ((model_adv350B2Span11_57.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_57_0_valid : leaf_adv350B2Span11_57_0.Valid model_adv350B2Span11_57 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_57) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_57_0 (by decide +kernel)

private theorem valid_adv350B2Span11_57 : tree_adv350B2Span11_57.Valid model_adv350B2Span11_57 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_57_0_valid

theorem middlePrimal_replay_adv350B2Span11_57 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_57.orders model_adv350B2Span11_57.signs := by
    simpa only [model_adv350B2Span11_57,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_57.orders model_adv350B2Span11_57.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_57.orders model_adv350B2Span11_57.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_57.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_57.extra.eval (chartPoint p X)≤model_adv350B2Span11_57.extra.bound := by
    simp only [model_adv350B2Span11_57,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_57.signs i (model_adv350B2Span11_57.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_57 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_57,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_57 valid_adv350B2Span11_57

private def model_adv350B2Span11_58 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 44258755391356664256752518920933071153277637139481152639708089681706152109924493528165798741195698318558965849940467824201856146404598044911471030066380924 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_58_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4211670994341207757130593683647577624581932599777013400700925711232223488881647764510884120769928001209992834815553122397151689147126564858197748273296208186299581977020413657421060109979124992806039199869463238804012916738246075531747730837856290 (-121271610344335173/25000000000000000:ℚ) true)

private def tree_adv350B2Span11_58 : ChartTree 6 0 :=
  .leaf leaf_adv350B2Span11_58_0

private theorem support_adv350B2Span11_58 : ∀ j, ((model_adv350B2Span11_58.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_58_0_valid : leaf_adv350B2Span11_58_0.Valid model_adv350B2Span11_58 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_58) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_58_0 (by decide +kernel)

private theorem valid_adv350B2Span11_58 : tree_adv350B2Span11_58.Valid model_adv350B2Span11_58 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_58_0_valid

theorem middlePrimal_replay_adv350B2Span11_58 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_58.orders model_adv350B2Span11_58.signs := by
    simpa only [model_adv350B2Span11_58,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_58.orders model_adv350B2Span11_58.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_58.orders model_adv350B2Span11_58.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_58.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_58.extra.eval (chartPoint p X)≤model_adv350B2Span11_58.extra.bound := by
    simp only [model_adv350B2Span11_58,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_58.signs i (model_adv350B2Span11_58.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_58 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_58,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_58 valid_adv350B2Span11_58
private def model_adv350B2Span11_59 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 77896252567984793784805730496894104859067842224985612028289454713091899805587649011875227080730872020542436497821880735577042755436324044611849333013365299829600474223764698329778716111951616695704487334881106555420798188169635688699774541139444752998406292627285876309112395508674666287599893540295475006037042113353870673561814808322286002003046982751662844262226033651735865870043789496161960279533898140499888350652578142565543471382652 j.val
  caps := ![cap_adv350B2Span11_51_0,cap_adv350B2Span11_50_1,cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_4,cap_adv350B2Span11_51_3,cap_adv350B2Span11_50_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_59_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4213356230801392732309170037612820576077814665821185843274217348129501589578678604664921293676037879663616689046297732357341846573040899667487902364462410359876038717326900494731608348752003451481086032300708078949061774255285088350953566095360128 (-242640273137889447/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_59_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4030535892994046489884711461192754773121595262027491541971490353493952806963526026788254703893964754155217944656948781106097555803296087683182946307937500968210049700517700202521239858786306377599763363303326936195480974348042826690350172301127810 (-1160559733508027019/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_59_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3860381214179572712346139427411449278443817831641467451066784582411453537455739727631147495271330011290994309479649898318642635774937380748516530179050056224098501030498889634947850079313347724732757870342819283909773605935248800328936601380438146 (-1111565100115549863/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_59_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3994952997709444126240742646526256412461401773537464514203941736425529331415103675106495172905848440646976575143212724625548064782072624280317651520170545593546533515011145043048554965122486547792920774757173076694208900384550051037801285980901506 (-230062787228016213/50000000000000000:ℚ) true)

private def tree_adv350B2Span11_59 : ChartTree 17 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv350B2Span11_59_0)
        (.leaf leaf_adv350B2Span11_59_1))
      (.leaf leaf_adv350B2Span11_59_2))
    (.leaf leaf_adv350B2Span11_59_3)

private theorem support_adv350B2Span11_59 : ∀ j, ((model_adv350B2Span11_59.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_59_0_valid : leaf_adv350B2Span11_59_0.Valid model_adv350B2Span11_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_59_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_59_1_valid : leaf_adv350B2Span11_59_1.Valid model_adv350B2Span11_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_59_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_59_2_valid : leaf_adv350B2Span11_59_2.Valid model_adv350B2Span11_59 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_59) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_59_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_59_3_valid : leaf_adv350B2Span11_59_3.Valid model_adv350B2Span11_59 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_59) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B2Span11_59_3 (by decide +kernel)

private theorem valid_adv350B2Span11_59 : tree_adv350B2Span11_59.Valid model_adv350B2Span11_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B2Span11_59_0_valid,leaf_adv350B2Span11_59_1_valid⟩,leaf_adv350B2Span11_59_2_valid⟩,leaf_adv350B2Span11_59_3_valid⟩

theorem middlePrimal_replay_adv350B2Span11_59 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_59.orders model_adv350B2Span11_59.signs := by
    simpa only [model_adv350B2Span11_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_59.orders model_adv350B2Span11_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_59.orders model_adv350B2Span11_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_59.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_51_0_valid
    · exact cap_adv350B2Span11_50_1_valid
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_51_3_valid
    · exact cap_adv350B2Span11_50_3_valid
  have hExtra : model_adv350B2Span11_59.extra.eval (chartPoint p X)≤model_adv350B2Span11_59.extra.bound := by
    simp only [model_adv350B2Span11_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_59.signs i (model_adv350B2Span11_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_59 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_59 valid_adv350B2Span11_59
private def model_adv350B2Span11_60 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 2626700205271534073610224444462851819206831429905332478024200325554064230223607734965705611341402599518596658044639260549306789870040499445647394085184989534573914461897509984489519056283877709320478715159073148390522606618879113458337663484773160631095039944338354544339415422207328779573606243400175673398258527576311444717862308973873172860878441161226860040618729970583957596672168817439115876172444438009044861030014141181729574648589472110953775512479074883179807325718608917716046081059887624061466852801165921392164445682642208783894407 j.val
  caps := ![cap_adv350B2Span11_51_0,cap_adv350B2Span11_50_0,cap_adv350B2Span11_50_2,cap_adv350B2Span11_50_3,cap_adv350B2Span11_50_4,cap_adv350B2Span11_51_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_60_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4225160752195962946894331597720845706656435630502822251107007594815091313175082858581501842639285880840075897140929410430346365563582197256171179824106570340823377093188910674439832457955884977388520117199542964100667486217290945886267018655907970 (-608300185444906353/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_60_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3896994578163369739997794629412072315733204087347452863667156411556893639999738885397466979006808347877928389720143013833955504782744222999682902963237171277632088176483172474559213979564969912815831667339149729717931026350328883740467018244628608 (-1122107628343932441/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_60_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3991417517478791407488044637994043441187947937870055373323049034479608383613364461615945676438912045086568097843962300715937497501848551613306566576067218911522107902433637629325544947702638226665855397658478795282064352856837113510946585734586496 (-1149295926306629481/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_60_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4079434787054178484868808513291469426889569322078544674913617840749771507559131109281837826925778190661208314566224960593234025397167538128542483562218765055143822921391413275934475313735475420943233221896364866939084502953325352758192584276611202 (-1174639771805136249/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_60_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4177538730805864256549415747010302622663201897929212943801897202666472704739463717113355600749107243830077679683374655224411641356956027149167980166175809738428318862743803934766105195446488855675648866013450660241392154265756539868604928121630850 (-1202888006775466389/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_60 : ChartTree 21 6 :=
  .split 2 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350B2Span11_60_0)
          (.leaf leaf_adv350B2Span11_60_1))
        (.leaf leaf_adv350B2Span11_60_2))
      (.leaf leaf_adv350B2Span11_60_3))
    (.leaf leaf_adv350B2Span11_60_4)

private theorem support_adv350B2Span11_60 : ∀ j, ((model_adv350B2Span11_60.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_60_0_valid : leaf_adv350B2Span11_60_0.Valid model_adv350B2Span11_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B2Span11_60_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_60_1_valid : leaf_adv350B2Span11_60_1.Valid model_adv350B2Span11_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B2Span11_60_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_60_2_valid : leaf_adv350B2Span11_60_2.Valid model_adv350B2Span11_60 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_60) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_60_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_60_3_valid : leaf_adv350B2Span11_60_3.Valid model_adv350B2Span11_60 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_60) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_60_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_60_4_valid : leaf_adv350B2Span11_60_4.Valid model_adv350B2Span11_60 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_60) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_60_4 (by decide +kernel)

private theorem valid_adv350B2Span11_60 : tree_adv350B2Span11_60.Valid model_adv350B2Span11_60 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_60_0_valid,leaf_adv350B2Span11_60_1_valid⟩,leaf_adv350B2Span11_60_2_valid⟩,leaf_adv350B2Span11_60_3_valid⟩,leaf_adv350B2Span11_60_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_60 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_60.orders model_adv350B2Span11_60.signs := by
    simpa only [model_adv350B2Span11_60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_60.orders model_adv350B2Span11_60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_60.orders model_adv350B2Span11_60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_60.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_51_0_valid
    · exact cap_adv350B2Span11_50_0_valid
    · exact cap_adv350B2Span11_50_2_valid
    · exact cap_adv350B2Span11_50_3_valid
    · exact cap_adv350B2Span11_50_4_valid
    · exact cap_adv350B2Span11_51_3_valid
  have hExtra : model_adv350B2Span11_60.extra.eval (chartPoint p X)≤model_adv350B2Span11_60.extra.bound := by
    simp only [model_adv350B2Span11_60,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_60.signs i (model_adv350B2Span11_60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_60 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_60 valid_adv350B2Span11_60

private def model_adv350B2Span11_61 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 250257048543478843142980493319564822018183795805385208729271072848820104233084 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_61_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4198648909139352441282412098417121862796673176609112041052168824982052130882080705336504324667364758786134532847304988738401279973643289470277339385815888148884915245625198102253601740292840370060010409872559360750908324885553025011443348686655522 (-1208966510649922131/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_61 : ChartTree 3 0 :=
  .leaf leaf_adv350B2Span11_61_0

private theorem support_adv350B2Span11_61 : ∀ j, ((model_adv350B2Span11_61.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_61_0_valid : leaf_adv350B2Span11_61_0.Valid model_adv350B2Span11_61 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_61) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_61_0 (by decide +kernel)

private theorem valid_adv350B2Span11_61 : tree_adv350B2Span11_61.Valid model_adv350B2Span11_61 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_61_0_valid

theorem middlePrimal_replay_adv350B2Span11_61 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_61.orders model_adv350B2Span11_61.signs := by
    simpa only [model_adv350B2Span11_61,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_61.orders model_adv350B2Span11_61.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_61.orders model_adv350B2Span11_61.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_61.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_61.extra.eval (chartPoint p X)≤model_adv350B2Span11_61.extra.bound := by
    simp only [model_adv350B2Span11_61,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_61.signs i (model_adv350B2Span11_61.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_61 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_61,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_61 valid_adv350B2Span11_61

private def model_adv350B2Span11_62 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 250257048543478843142980493319564822018183795805385208729271072848820104233084 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B2Span11_62_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 13 45466394893026071239961181275452508419078396458487977258635506778164721026021978640438083270999127969162450241547961528909619150509466190286489014232658712816818725948729578488260419426731576659619840 (-607773802259541399/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_62 : ChartTree 3 0 :=
  .leaf leaf_adv350B2Span11_62_0

private theorem support_adv350B2Span11_62 : ∀ j, ((model_adv350B2Span11_62.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_62_0_valid : leaf_adv350B2Span11_62_0.Valid model_adv350B2Span11_62 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_62) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B2Span11_62_0 (by decide +kernel)

private theorem valid_adv350B2Span11_62 : tree_adv350B2Span11_62.Valid model_adv350B2Span11_62 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B2Span11_62_0_valid

theorem middlePrimal_replay_adv350B2Span11_62 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_62.orders model_adv350B2Span11_62.signs := by
    simpa only [model_adv350B2Span11_62,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_62.orders model_adv350B2Span11_62.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_62.orders model_adv350B2Span11_62.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_62.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B2Span11_62.extra.eval (chartPoint p X)≤model_adv350B2Span11_62.extra.bound := by
    simp only [model_adv350B2Span11_62,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_62.signs i (model_adv350B2Span11_62.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_62 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_62,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_62 valid_adv350B2Span11_62
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 13) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 13 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 13 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_50 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_51 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_52 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_53 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_54 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_55 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_56 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_57 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_58 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_59 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_60 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_61 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_62 p ha hb X h

#print axioms solution
