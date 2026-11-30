-- Prove2me | solution 1 for Hlawka320.advB0Span5p37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:22:24.204374+00:00
-- url     : https://prove2.me/submissions/917372dd-78df-4f85-b8c2-d0fa78b45fd9

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span5p37_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_0_valid : cap_adv320B0Span5p37_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_1_valid : cap_adv320B0Span5p37_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_2_valid : cap_adv320B0Span5p37_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_3_valid : cap_adv320B0Span5p37_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_4_valid : cap_adv320B0Span5p37_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_5_valid : cap_adv320B0Span5p37_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_6_valid : cap_adv320B0Span5p37_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_7_valid : cap_adv320B0Span5p37_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_0_8_valid : cap_adv320B0Span5p37_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p37_0 : ChartReplay 64 36 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 36295883347124472977613013716545944279591801902379676708238894446837094714430069844379670039693985923243993591809956398151551071356514628400776234128199450086363853134343600833943378289406574220677157095107517000679307687188658391672406481174096018641623008095144196244237727198327251550270222815803290389712928531961093928130095772517111592989491896140676262389389242072541453554911088617205655329482170044124243741381342708443092766539483759506809045301745147487909620923701680419939451580088749115518332451649042267920654318715055071635335802775145929902353924851991691229331236933779131146312314277157098489290711101136573099434994737267019730390252501616611618764316569160380434174320695057444148575075630199739317589648061823754272483494416368649541454736008797317821142504165064664831333272787239201231254726715147127153454641085868640206191550651686249573360346446119820125218595198616323348970194435220931212333591236468725 j.val
  caps := ![cap_adv320B0Span5p37_0_0,cap_adv320B0Span5p37_0_1,cap_adv320B0Span5p37_0_2,cap_adv320B0Span5p37_0_3,cap_adv320B0Span5p37_0_4,cap_adv320B0Span5p37_0_5,cap_adv320B0Span5p37_0_6,cap_adv320B0Span5p37_0_7,cap_adv320B0Span5p37_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_0_0 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2307752077960012826360716314385206715350907058468440931933493502217529299137931691650592644274407933001565167941537194722976693063890755813666528768240763151259373395323311474053621467176465765042620994081897406952491141926128662991117459544219777 (-993300943800398470317/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_1 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2758274545644618253635462756056026477496099040183139700787771726323602298816912737024482930661770549706397767439759575425497734438458706208473891926059668188555729758987316714089700250076322699447550580283369942797296609654116495899410095279411329 (-979091107594091068731/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_2 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2228438781208701098211557264654275962885569184999435009404863859014794482103162211456185171303070163752231065272747396622753458859345093715389548902320937093245948665824604059268197182577210042545612490016255559691750872083556564692169561660936450 (-984349319868399319719/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_3 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 1899924620172891956202688330451209918267590940095843518955197178059632973466654511497694789292887074629810969823256853965299439322326036712823397507024637361359936259601163475328974864618274952713285726393388992662007852323971508040200600130556033 (-977257471311513182943/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_4 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 3248212636425368387071884052042368313080622625487118201984458447495622504843035942528551735165923298091306131398602624270648372306409818533751090028479325515822637649762510400837541126716959746745002607711534297972336452348793112782578889622487296 (-233824045486724624073/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_5 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2720960050361977015808116957354006716523691489376766784130050142807567547126770425799214782495270390512527753835126740207991251141423929903188011150331351632485356032194194020612792765140056689693630309043379234641470783062176856782821063417069825 (-241487828531751002469/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_6 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2386160895019207268491385843735455638367116843092812924629983523093454101360223193086635697185399603605597648196458037691956349445389920504944507373068480838917196347872741204361895437904535741690153534818372885927110807586691485260567606303850755 (-977691948073832776077/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_7 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 2016478230546277528028051800405683569209292547120939728895843349408615461148636569727595799972016162588400180292406483038220974229721385661182313189302957711344882447547438969871274386056745580239558808610308776074797894494081751289706732704997639 (-98983384621317613737/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_8 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 1713441172171138900028874326676993783585743654238694060630158609498276517760169806066308247606867989048854270979021944362557543966059788791392347752052317323513986333538093349018150067638567841366840872276934581317665901002352369572132919594955009 (-1963452869262085268127/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_0_9 : ReplayLeaf 36 9 := (decodeReplayLeaf 16 1839567081919963318092473631692823792165444359457200441119557088611591669368531725677552736948721703582630909327889940943875457205955680726766205048308840675413883119547711643838770416709492245701250878946019835089909312348563922978409156293316867 (-497185735027134285423/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_0 : ChartTree 36 9 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_adv320B0Span5p37_0_0)
      (.split 1 true
        (.leaf leaf_adv320B0Span5p37_0_1)
        (.split 2 true
          (.split 0 true
            (.leaf leaf_adv320B0Span5p37_0_2)
            (.leaf leaf_adv320B0Span5p37_0_3))
          (.leaf leaf_adv320B0Span5p37_0_4))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv320B0Span5p37_0_5)
        (.leaf leaf_adv320B0Span5p37_0_6))
      (.split 1 true
        (.leaf leaf_adv320B0Span5p37_0_7)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p37_0_8)
          (.leaf leaf_adv320B0Span5p37_0_9))))

private theorem support_adv320B0Span5p37_0 : ∀ j, ((model_adv320B0Span5p37_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_0_0_valid : leaf_adv320B0Span5p37_0_0.Valid model_adv320B0Span5p37_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p37_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_1_valid : leaf_adv320B0Span5p37_0_1.Valid model_adv320B0Span5p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p37_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_2_valid : leaf_adv320B0Span5p37_0_2.Valid model_adv320B0Span5p37_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_adv320B0Span5p37_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_3_valid : leaf_adv320B0Span5p37_0_3.Valid model_adv320B0Span5p37_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span5p37_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_4_valid : leaf_adv320B0Span5p37_0_4.Valid model_adv320B0Span5p37_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p37_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_5_valid : leaf_adv320B0Span5p37_0_5.Valid model_adv320B0Span5p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p37_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_6_valid : leaf_adv320B0Span5p37_0_6.Valid model_adv320B0Span5p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p37_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_7_valid : leaf_adv320B0Span5p37_0_7.Valid model_adv320B0Span5p37_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p37_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_8_valid : leaf_adv320B0Span5p37_0_8.Valid model_adv320B0Span5p37_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p37_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_0_9_valid : leaf_adv320B0Span5p37_0_9.Valid model_adv320B0Span5p37_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p37_0_9 (by decide +kernel)

private theorem valid_adv320B0Span5p37_0 : tree_adv320B0Span5p37_0.Valid model_adv320B0Span5p37_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p37_0_0_valid,⟨leaf_adv320B0Span5p37_0_1_valid,⟨⟨leaf_adv320B0Span5p37_0_2_valid,leaf_adv320B0Span5p37_0_3_valid⟩,leaf_adv320B0Span5p37_0_4_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p37_0_5_valid,leaf_adv320B0Span5p37_0_6_valid⟩,⟨leaf_adv320B0Span5p37_0_7_valid,⟨leaf_adv320B0Span5p37_0_8_valid,leaf_adv320B0Span5p37_0_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p37_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_0.orders model_adv320B0Span5p37_0.signs := by
    simpa only [model_adv320B0Span5p37_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_0.orders model_adv320B0Span5p37_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_0.orders model_adv320B0Span5p37_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p37_0_0_valid
    · exact cap_adv320B0Span5p37_0_1_valid
    · exact cap_adv320B0Span5p37_0_2_valid
    · exact cap_adv320B0Span5p37_0_3_valid
    · exact cap_adv320B0Span5p37_0_4_valid
    · exact cap_adv320B0Span5p37_0_5_valid
    · exact cap_adv320B0Span5p37_0_6_valid
    · exact cap_adv320B0Span5p37_0_7_valid
    · exact cap_adv320B0Span5p37_0_8_valid
  have hExtra : model_adv320B0Span5p37_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_0.extra.bound := by
    simp only [model_adv320B0Span5p37_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_0.signs i (model_adv320B0Span5p37_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_0 valid_adv320B0Span5p37_0
private def cap_adv320B0Span5p37_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_1_5_valid : cap_adv320B0Span5p37_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p37_1_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p37_1_6_valid : cap_adv320B0Span5p37_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p37_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p37_1 : ChartReplay 64 42 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 11366173288502911640367325119420605612098629030575095241180166146697793332586446253032895671918797444336910709997570792481542201670531308835157582390368831731769278048803985104129969674961499101752453621233710633044225219289598626982928556472302369478899298946065148392791501717142594880441943289623094232397065302749923315784288363889226374478358704000926490319781277977614157011302686465876777323323954268129330860485461101061766822071580544271481817188864731642054629321131519981597581058367725261339348717058415612599233000066584303473633928893352458144652884513353970827214529887214900285986798026088340348783280220764472933042104810836566677151874286254603739326597837933362535270594785122401655012385864242475892859015142468790004691943758309759582980651215422186335636321672511993132008288461981342644756962092093974891798863419897165953795953928952377964131548307375357697032789347456759632643992738852631183132250567320634992682999438015914498405416056569369562667595495181605152165580206889458507072005574051707993057776921838632351322024666215446444855106614651685254104462121 j.val
  caps := ![cap_adv320B0Span5p37_0_0,cap_adv320B0Span5p37_0_1,cap_adv320B0Span5p37_0_3,cap_adv320B0Span5p37_0_2,cap_adv320B0Span5p37_0_5,cap_adv320B0Span5p37_1_5,cap_adv320B0Span5p37_1_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_1_0 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2217009491907568724090398423204171269784278879656903606240767699461403754042193127854086805927917906006698855613843768774070656101480501662056272535466536076562695542783851900234465143921396609478338459108977185930007185907314827796730562963910785 (-993490331291354699577/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_1 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3348896033838393000804727777567934174859229932245675734078591229722036104605551863732101977240325068519201578651280442300804812278343771090627177540866789651462548272858773292989231951684289661004282336185176581258169493086840780208655945282891907 (-482143566314242161/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_2 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2675066190774975261355215349987023326372356527559745141701997811564136182383934401762712001208349563388055970366965000855113027376309991843451659385376938045199001537612562966990625868535084020726707891525588509487390091923199475142270355835330818 (-775135550984136447/195312500000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_3 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2366350067857533262485718463928675036082223397484709058020199045440640054026432430021195807018986156559070280089918552485230805373307133708713171362455807456825253899937701005495659666646997858210579631873960502917329893795784345620042812855820801 (-1979386702208604602169/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_4 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2217508967863681458503859275553319734542091305911350408155438480401838397746484519494912470407779382731352970480040572050116136733798589259293037261344918627511223097248147905678106080999606154293740281319633822596319070670974840902179368926490883 (-1961899787839255532499/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_5 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2229877613698046526938278381670963637939494208334286929202077888504065147746047998681403681282296345331539477292789298850733038291040743266953876482164273003981334447121104840014263750404293124710753992134339164117166398599705107649797213738885251 (-980710607167389909051/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_6 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2891507126197666877571578372082598378227852919131732618844964680575222471060416489529119646360584990656717263906728195391492165930512589776442954621400820988015020711609840089529037283692708141886867321426864212414054205793473112751088717365715073 (-1956316143841845634899/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_7 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2182781323570890401465345744212613876597869959755201904581180837165502778663386008056686650515869416037904594350653941043563580680000966197357222626412453964061753307721228257257936517815885803337217505604806475199118464409466611529543399870894338 (-246062835871774026717/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_8 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 1358460593927042892935843563676492511728142019917424693378317457885854931777501645395609071994818142669505923036178819499439457980028611771659019053418697137015824246954572288779981375178502144245564333033194260003450714796973510278040555186426114 (-247418391830853091539/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_9 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 1688255430484868186757513502725112847030913199723837063884497867486393167712179389739198387274833391820523635737344932775197237476422659039416235896983901046769449862027363874972597640357845336343750063325271163057214959267200870792742541382746626 (-1963183079446064394099/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_10 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 2237051146975118652662930562695905770305961803831809051769431922105856463644923119535794279983133950826581419938194018675195477662553885008738097467212881324513478746091084278883035761307173569254370234868384212925413044557071015391706366102872200 (-61893947805090957/15625000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_11 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3060840154561806981261045655514907321286686800635375070132819469164550909311581166927826869782305381500045255084456229457611239699156814623142553563994848500887547643156291172570817792452345041551342479588877466364042133253077261449486502837239939 (-182534990513731575717/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_12 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 3168135591552178886507263905560133922006988670906792397545040006838234758163575450559732829530771011444799230418442142545151674579812861553357402869041090220780261002659823239082595954774772022160375928749363967566977316581200622962959307875303553 (-364895468140699106259/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p37_1_13 : ReplayLeaf 42 7 := (decodeReplayLeaf 16 1475079530004326131325368922009959379824237213007088183840336126486209336449758924708662011662103729452428372524881193903189209110779625244775958862393813254710357336857819214338268266197363782216344109582921334915487094376664524237016249386369538 (-994410461768314508427/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_1 : ChartTree 42 7 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B0Span5p37_1_0)
        (.split 0 true
          (.leaf leaf_adv320B0Span5p37_1_1)
          (.leaf leaf_adv320B0Span5p37_1_2)))
      (.split 1 true
        (.leaf leaf_adv320B0Span5p37_1_3)
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B0Span5p37_1_4)
              (.leaf leaf_adv320B0Span5p37_1_5))
            (.split 0 false
              (.leaf leaf_adv320B0Span5p37_1_6)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p37_1_7)
                (.leaf leaf_adv320B0Span5p37_1_8))))
          (.leaf leaf_adv320B0Span5p37_1_9))))
    (.split 2 true
      (.leaf leaf_adv320B0Span5p37_1_10)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p37_1_11)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p37_1_12)
          (.leaf leaf_adv320B0Span5p37_1_13))))

private theorem support_adv320B0Span5p37_1 : ∀ j, ((model_adv320B0Span5p37_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_1_0_valid : leaf_adv320B0Span5p37_1_0.Valid model_adv320B0Span5p37_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p37_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_1_valid : leaf_adv320B0Span5p37_1_1.Valid model_adv320B0Span5p37_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p37_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_2_valid : leaf_adv320B0Span5p37_1_2.Valid model_adv320B0Span5p37_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span5p37_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_3_valid : leaf_adv320B0Span5p37_1_3.Valid model_adv320B0Span5p37_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p37_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_4_valid : leaf_adv320B0Span5p37_1_4.Valid model_adv320B0Span5p37_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p37_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_5_valid : leaf_adv320B0Span5p37_1_5.Valid model_adv320B0Span5p37_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p37_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_6_valid : leaf_adv320B0Span5p37_1_6.Valid model_adv320B0Span5p37_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p37_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_7_valid : leaf_adv320B0Span5p37_1_7.Valid model_adv320B0Span5p37_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p37_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_8_valid : leaf_adv320B0Span5p37_1_8.Valid model_adv320B0Span5p37_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p37_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_9_valid : leaf_adv320B0Span5p37_1_9.Valid model_adv320B0Span5p37_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p37_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_10_valid : leaf_adv320B0Span5p37_1_10.Valid model_adv320B0Span5p37_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p37_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_11_valid : leaf_adv320B0Span5p37_1_11.Valid model_adv320B0Span5p37_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span5p37_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_12_valid : leaf_adv320B0Span5p37_1_12.Valid model_adv320B0Span5p37_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p37_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p37_1_13_valid : leaf_adv320B0Span5p37_1_13.Valid model_adv320B0Span5p37_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p37_1_13 (by decide +kernel)

private theorem valid_adv320B0Span5p37_1 : tree_adv320B0Span5p37_1.Valid model_adv320B0Span5p37_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p37_1_0_valid,⟨leaf_adv320B0Span5p37_1_1_valid,leaf_adv320B0Span5p37_1_2_valid⟩⟩,⟨leaf_adv320B0Span5p37_1_3_valid,⟨⟨⟨leaf_adv320B0Span5p37_1_4_valid,leaf_adv320B0Span5p37_1_5_valid⟩,⟨leaf_adv320B0Span5p37_1_6_valid,⟨leaf_adv320B0Span5p37_1_7_valid,leaf_adv320B0Span5p37_1_8_valid⟩⟩⟩,leaf_adv320B0Span5p37_1_9_valid⟩⟩⟩,⟨leaf_adv320B0Span5p37_1_10_valid,⟨leaf_adv320B0Span5p37_1_11_valid,⟨leaf_adv320B0Span5p37_1_12_valid,leaf_adv320B0Span5p37_1_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p37_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_1.orders model_adv320B0Span5p37_1.signs := by
    simpa only [model_adv320B0Span5p37_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_1.orders model_adv320B0Span5p37_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_1.orders model_adv320B0Span5p37_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p37_0_0_valid
    · exact cap_adv320B0Span5p37_0_1_valid
    · exact cap_adv320B0Span5p37_0_3_valid
    · exact cap_adv320B0Span5p37_0_2_valid
    · exact cap_adv320B0Span5p37_0_5_valid
    · exact cap_adv320B0Span5p37_1_5_valid
    · exact cap_adv320B0Span5p37_1_6_valid
  have hExtra : model_adv320B0Span5p37_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_1.extra.bound := by
    simp only [model_adv320B0Span5p37_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_1.signs i (model_adv320B0Span5p37_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_1 valid_adv320B0Span5p37_1

private def model_adv320B0Span5p37_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 162070044729609934796598893932214805707141620853048440881258136187671172072750233271062138345535373789171084624229995508635859897281431454782453031032595055134634864638831718636044558725455041557549353829517680320546 (-946513939336125837/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_2 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_2_0

private theorem support_adv320B0Span5p37_2 : ∀ j, ((model_adv320B0Span5p37_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_2_0_valid : leaf_adv320B0Span5p37_2_0.Valid model_adv320B0Span5p37_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_2_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_2 : tree_adv320B0Span5p37_2.Valid model_adv320B0Span5p37_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_2_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_2.orders model_adv320B0Span5p37_2.signs := by
    simpa only [model_adv320B0Span5p37_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_2.orders model_adv320B0Span5p37_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_2.orders model_adv320B0Span5p37_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_2.extra.bound := by
    simp only [model_adv320B0Span5p37_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_2.signs i (model_adv320B0Span5p37_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_2 valid_adv320B0Span5p37_2

private def model_adv320B0Span5p37_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 162070044729609933063547841057343497879359631470846731789148890707058985357607220769731915999340763608534254723106533954555574752296222452910714490486080797737459207534776444158547747827431250265880837425588684214306 (-118314240555944200263/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_3 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_3_0

private theorem support_adv320B0Span5p37_3 : ∀ j, ((model_adv320B0Span5p37_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_3_0_valid : leaf_adv320B0Span5p37_3_0.Valid model_adv320B0Span5p37_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_3_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_3 : tree_adv320B0Span5p37_3.Valid model_adv320B0Span5p37_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_3_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_3.orders model_adv320B0Span5p37_3.signs := by
    simpa only [model_adv320B0Span5p37_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_3.orders model_adv320B0Span5p37_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_3.orders model_adv320B0Span5p37_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_3.extra.bound := by
    simp only [model_adv320B0Span5p37_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_3.signs i (model_adv320B0Span5p37_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_3 valid_adv320B0Span5p37_3

private def model_adv320B0Span5p37_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 469715302045187434616979954685969697687507957413465262042732452081641641592348038475675590827443769965528140173057174452559103905192144845869870927825957516807100049429892714654098178232446537183340124392697274545071837707917918208 (-1811755933726255330779/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_4 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p37_4_0

private theorem support_adv320B0Span5p37_4 : ∀ j, ((model_adv320B0Span5p37_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_4_0_valid : leaf_adv320B0Span5p37_4_0.Valid model_adv320B0Span5p37_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_4 : tree_adv320B0Span5p37_4.Valid model_adv320B0Span5p37_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_4.orders model_adv320B0Span5p37_4.signs := by
    simpa only [model_adv320B0Span5p37_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_4.orders model_adv320B0Span5p37_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_4.orders model_adv320B0Span5p37_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_4.extra.bound := by
    simp only [model_adv320B0Span5p37_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_4.signs i (model_adv320B0Span5p37_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_4 valid_adv320B0Span5p37_4

private def model_adv320B0Span5p37_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1966741693219947128873827588962523017861968397970387478292597135167413669271051389070654137025526454365343224627416626875638933165876148669278393385936175366673308270716018120529883175729865265844499876271089988728725081850014272769239385274843136 (-1792062992176456231299/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_5 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p37_5_0

private theorem support_adv320B0Span5p37_5 : ∀ j, ((model_adv320B0Span5p37_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_5_0_valid : leaf_adv320B0Span5p37_5_0.Valid model_adv320B0Span5p37_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_5 : tree_adv320B0Span5p37_5.Valid model_adv320B0Span5p37_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_5.orders model_adv320B0Span5p37_5.signs := by
    simpa only [model_adv320B0Span5p37_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_5.orders model_adv320B0Span5p37_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_5.orders model_adv320B0Span5p37_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_5.extra.bound := by
    simp only [model_adv320B0Span5p37_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_5.signs i (model_adv320B0Span5p37_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_5 valid_adv320B0Span5p37_5

private def model_adv320B0Span5p37_6 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 10319316685622884404796790274213667564570697164119213763529148793720107357701137876588853495492723497582 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 658710121055442170398687048440344641344225951491562220062502066701724615662999190957933869296264190811651715078728038018163006592837493307521662559880877304417270905538112715728095241728882233479034170799570981482558424082093612844168059509342208 (-59959557217414228299/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_6 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_6_0

private theorem support_adv320B0Span5p37_6 : ∀ j, ((model_adv320B0Span5p37_6.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_6_0_valid : leaf_adv320B0Span5p37_6_0.Valid model_adv320B0Span5p37_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_6_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_6 : tree_adv320B0Span5p37_6.Valid model_adv320B0Span5p37_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_6_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_6 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_6.orders model_adv320B0Span5p37_6.signs := by
    simpa only [model_adv320B0Span5p37_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_6.orders model_adv320B0Span5p37_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_6.orders model_adv320B0Span5p37_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_6.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_6.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_6.extra.bound := by
    simp only [model_adv320B0Span5p37_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_6.signs i (model_adv320B0Span5p37_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_6 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_6 valid_adv320B0Span5p37_6

private def model_adv320B0Span5p37_7 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2188168236305300757382614414606620376891704171999912 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 10 760834215112693147146892279119949692699325759986702766967112211309943908591050082313832069477254633835388205626533138991960206796094050549445460228595712 (-496218833186016081/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_7 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_7_0

private theorem support_adv320B0Span5p37_7 : ∀ j, ((model_adv320B0Span5p37_7.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_7_0_valid : leaf_adv320B0Span5p37_7_0.Valid model_adv320B0Span5p37_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_7_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_7 : tree_adv320B0Span5p37_7.Valid model_adv320B0Span5p37_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_7_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_7 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_7.orders model_adv320B0Span5p37_7.signs := by
    simpa only [model_adv320B0Span5p37_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_7.orders model_adv320B0Span5p37_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_7.orders model_adv320B0Span5p37_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_7.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_7.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_7.extra.bound := by
    simp only [model_adv320B0Span5p37_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_7.signs i (model_adv320B0Span5p37_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_7 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_7 valid_adv320B0Span5p37_7

private def model_adv320B0Span5p37_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2235804150135376587699884888319957457456969104393653483064554086074286133045357614512222264244690259180351127403909544219637429723942526171296118540223496168368318604473197043774395099278732901880618184613520516113759508723197844626243841036951552 (-57115744131907460181/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_8 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p37_8_0

private theorem support_adv320B0Span5p37_8 : ∀ j, ((model_adv320B0Span5p37_8.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_8_0_valid : leaf_adv320B0Span5p37_8_0.Valid model_adv320B0Span5p37_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_8_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_8 : tree_adv320B0Span5p37_8.Valid model_adv320B0Span5p37_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_8_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_8 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_8.orders model_adv320B0Span5p37_8.signs := by
    simpa only [model_adv320B0Span5p37_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_8.orders model_adv320B0Span5p37_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_8.orders model_adv320B0Span5p37_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_8.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_8.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_8.extra.bound := by
    simp only [model_adv320B0Span5p37_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_8.signs i (model_adv320B0Span5p37_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_8 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_8 valid_adv320B0Span5p37_8

private def model_adv320B0Span5p37_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2235240989432043265057971461398512314211218497824602617903226307293619603309121189600902268573490157533276695989989277114650886259030921279477218311113184581949079928734608046751560684135247622436375085044156629923247363860875352442741053105905664 (-49542698900291081403/12500000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_9 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p37_9_0

private theorem support_adv320B0Span5p37_9 : ∀ j, ((model_adv320B0Span5p37_9.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_9_0_valid : leaf_adv320B0Span5p37_9_0.Valid model_adv320B0Span5p37_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_9_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_9 : tree_adv320B0Span5p37_9.Valid model_adv320B0Span5p37_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_9_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_9 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_9.orders model_adv320B0Span5p37_9.signs := by
    simpa only [model_adv320B0Span5p37_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_9.orders model_adv320B0Span5p37_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_9.orders model_adv320B0Span5p37_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_9.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_9.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_9.extra.bound := by
    simp only [model_adv320B0Span5p37_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_9.signs i (model_adv320B0Span5p37_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_9 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_9 valid_adv320B0Span5p37_9

private def model_adv320B0Span5p37_10 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29626234677582578991477528612298064904453514547149506838101997073251438894369535250389993164292127329509479693596450381349334945162525937011285082921985373843430116292096740636322498631027122613006336 (-945005219324702037/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_10 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p37_10_0

private theorem support_adv320B0Span5p37_10 : ∀ j, ((model_adv320B0Span5p37_10.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_10_0_valid : leaf_adv320B0Span5p37_10_0.Valid model_adv320B0Span5p37_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_10_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_10 : tree_adv320B0Span5p37_10.Valid model_adv320B0Span5p37_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_10_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_10 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_10.orders model_adv320B0Span5p37_10.signs := by
    simpa only [model_adv320B0Span5p37_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_10.orders model_adv320B0Span5p37_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_10.orders model_adv320B0Span5p37_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_10.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_10.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_10.extra.bound := by
    simp only [model_adv320B0Span5p37_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_10.signs i (model_adv320B0Span5p37_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_10 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_10 valid_adv320B0Span5p37_10

private def model_adv320B0Span5p37_11 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 71478913429801473853114722608791785802219628085786463427599861472964532913710770156290945792075569903230792172251483716093435137452313011253692407220084156 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_11_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 207728081313595678421859286258908256680969494067921745280984078575695687423523791989010198210461472339545663005792865646630478998560973245784843236354844099020243897990037049417041562493537474998446135478081634046139962460678712363547918274875392 (-981665064318984561711/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_11 : ChartTree 6 0 :=
  .leaf leaf_adv320B0Span5p37_11_0

private theorem support_adv320B0Span5p37_11 : ∀ j, ((model_adv320B0Span5p37_11.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_11_0_valid : leaf_adv320B0Span5p37_11_0.Valid model_adv320B0Span5p37_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_11_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_11 : tree_adv320B0Span5p37_11.Valid model_adv320B0Span5p37_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_11_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_11 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_11.orders model_adv320B0Span5p37_11.signs := by
    simpa only [model_adv320B0Span5p37_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_11.orders model_adv320B0Span5p37_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_11.orders model_adv320B0Span5p37_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_11.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_11.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_11.extra.bound := by
    simp only [model_adv320B0Span5p37_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_11.signs i (model_adv320B0Span5p37_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_11 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_11 valid_adv320B0Span5p37_11

private def model_adv320B0Span5p37_12 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 702183593907077047907114096375757540647999154455099591703760411494436713975740154080626889782367963879357766956052805851338388672224367500307510417207874375185965708427279900342062474615557788231705989839812834336469137914218401826 (-910573830620644467783/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_12 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_12_0

private theorem support_adv320B0Span5p37_12 : ∀ j, ((model_adv320B0Span5p37_12.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_12_0_valid : leaf_adv320B0Span5p37_12_0.Valid model_adv320B0Span5p37_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_12_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_12 : tree_adv320B0Span5p37_12.Valid model_adv320B0Span5p37_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_12_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_12 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_12.orders model_adv320B0Span5p37_12.signs := by
    simpa only [model_adv320B0Span5p37_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_12.orders model_adv320B0Span5p37_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_12.orders model_adv320B0Span5p37_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_12.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_12.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_12.extra.bound := by
    simp only [model_adv320B0Span5p37_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_12.signs i (model_adv320B0Span5p37_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_12 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_12 valid_adv320B0Span5p37_12

private def model_adv320B0Span5p37_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3278532384567918817221980725714306455175959091443378426534663042693047683892876014238490941907118533409356321533289114759720553748181415662769983397497181791525525817130849569776845514000948556958149460600809310276053026476935673719647839464271906 (-1888052990347546431501/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_13 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_13_0

private theorem support_adv320B0Span5p37_13 : ∀ j, ((model_adv320B0Span5p37_13.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_13_0_valid : leaf_adv320B0Span5p37_13_0.Valid model_adv320B0Span5p37_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_13_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_13 : tree_adv320B0Span5p37_13.Valid model_adv320B0Span5p37_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_13_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_13 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_13.orders model_adv320B0Span5p37_13.signs := by
    simpa only [model_adv320B0Span5p37_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_13.orders model_adv320B0Span5p37_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_13.orders model_adv320B0Span5p37_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_13.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_13.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_13.extra.bound := by
    simp only [model_adv320B0Span5p37_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_13.signs i (model_adv320B0Span5p37_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_13 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_13 valid_adv320B0Span5p37_13

private def model_adv320B0Span5p37_14 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 5162821053700902296815812185099345370566111656838736705613534642934081312417140242343108091078398206832 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_14_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2744462665389505449262194579335457076499100170997086686438294818466359251883838246354950725618483499047239935730227017944050801274311219295396246476371177462249771819268712742740086079307875703917557318756114656419915500870998880823616696294846464 (-30341969865582470349/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p37_14 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_14_0

private theorem support_adv320B0Span5p37_14 : ∀ j, ((model_adv320B0Span5p37_14.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_14_0_valid : leaf_adv320B0Span5p37_14_0.Valid model_adv320B0Span5p37_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_14_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_14 : tree_adv320B0Span5p37_14.Valid model_adv320B0Span5p37_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_14_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_14 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_14.orders model_adv320B0Span5p37_14.signs := by
    simpa only [model_adv320B0Span5p37_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_14.orders model_adv320B0Span5p37_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_14.orders model_adv320B0Span5p37_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_14.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_14.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_14.extra.bound := by
    simp only [model_adv320B0Span5p37_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_14.signs i (model_adv320B0Span5p37_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_14 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_14 valid_adv320B0Span5p37_14

private def model_adv320B0Span5p37_15 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 11437724128111266057314206135350827241685717698241493931624775525892796410131057742593904864224090625456 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_15_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2329139161220984945303100519880043249379652655271073166913902532835689790497743790582187645173343684799283218014093936263753462833350420942692214388832402507703477341305789728333700894190681005313697281745650846901851715191114707697570592979722240 (-1987976208558835506933/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_15 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_15_0

private theorem support_adv320B0Span5p37_15 : ∀ j, ((model_adv320B0Span5p37_15.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_15_0_valid : leaf_adv320B0Span5p37_15_0.Valid model_adv320B0Span5p37_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_15_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_15 : tree_adv320B0Span5p37_15.Valid model_adv320B0Span5p37_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_15_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_15 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_15.orders model_adv320B0Span5p37_15.signs := by
    simpa only [model_adv320B0Span5p37_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_15.orders model_adv320B0Span5p37_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_15.orders model_adv320B0Span5p37_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_15.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_15.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_15.extra.bound := by
    simp only [model_adv320B0Span5p37_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_15.signs i (model_adv320B0Span5p37_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_15 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_15 valid_adv320B0Span5p37_15

private def model_adv320B0Span5p37_16 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_16_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 699668569187147655819452983501894255363307560141574186046801045585320332310697128008483910856840885503182344597060923269238699095138952498021092366028690200749120734221310715534014084127326096011628167038064591917594079744560885794 (-72584992759525287159/20000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_16 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_16_0

private theorem support_adv320B0Span5p37_16 : ∀ j, ((model_adv320B0Span5p37_16.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_16_0_valid : leaf_adv320B0Span5p37_16_0.Valid model_adv320B0Span5p37_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_16_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_16 : tree_adv320B0Span5p37_16.Valid model_adv320B0Span5p37_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_16_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_16 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_16.orders model_adv320B0Span5p37_16.signs := by
    simpa only [model_adv320B0Span5p37_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_16.orders model_adv320B0Span5p37_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_16.orders model_adv320B0Span5p37_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_16.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_16.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_16.extra.bound := by
    simp only [model_adv320B0Span5p37_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_16.signs i (model_adv320B0Span5p37_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_16 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_16 valid_adv320B0Span5p37_16

private def model_adv320B0Span5p37_17 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_17_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3048563115785100616906701549933827869077143787604879368883675819268815118780335453454087650716953914319869757774364742775700059721234402646855545724521184390516289014077575185200293129041098626830613772433133828938940997240343126671877204784971810 (-462714560734149482427/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_17 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p37_17_0

private theorem support_adv320B0Span5p37_17 : ∀ j, ((model_adv320B0Span5p37_17.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_17_0_valid : leaf_adv320B0Span5p37_17_0.Valid model_adv320B0Span5p37_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_17_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_17 : tree_adv320B0Span5p37_17.Valid model_adv320B0Span5p37_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_17_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_17 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_17.orders model_adv320B0Span5p37_17.signs := by
    simpa only [model_adv320B0Span5p37_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_17.orders model_adv320B0Span5p37_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_17.orders model_adv320B0Span5p37_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_17.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_17.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_17.extra.bound := by
    simp only [model_adv320B0Span5p37_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_17.signs i (model_adv320B0Span5p37_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_17 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_17 valid_adv320B0Span5p37_17

private def model_adv320B0Span5p37_18 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2817481747220148949929663236531186629364494127514414912434380717499544203799216639495371012051911283175009839412846689407638480054664606607940562332185338580816144827127724852957185264537095770377775951709968262940553523270228274780150314651709474 (-979013035293608602437/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_18 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_18_0

private theorem support_adv320B0Span5p37_18 : ∀ j, ((model_adv320B0Span5p37_18.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_18_0_valid : leaf_adv320B0Span5p37_18_0.Valid model_adv320B0Span5p37_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_18_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_18 : tree_adv320B0Span5p37_18.Valid model_adv320B0Span5p37_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_18_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_18 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_18.orders model_adv320B0Span5p37_18.signs := by
    simpa only [model_adv320B0Span5p37_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_18.orders model_adv320B0Span5p37_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_18.orders model_adv320B0Span5p37_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_18.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_18.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_18.extra.bound := by
    simp only [model_adv320B0Span5p37_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_18.signs i (model_adv320B0Span5p37_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_18 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_18 valid_adv320B0Span5p37_18

private def model_adv320B0Span5p37_19 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 213725912690089139463873885819904137592130779612500903180138583172708758657381 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_19_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2540264621216483626231016861560774544145251616566337569403021359300773033142642481808311614002642140096962196931223275741131546894051244397772201282513902882776989704263558940562567397368590573128150191160103312979402936942286093399767716231987200 (-495687545924812959447/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_19 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p37_19_0

private theorem support_adv320B0Span5p37_19 : ∀ j, ((model_adv320B0Span5p37_19.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_19_0_valid : leaf_adv320B0Span5p37_19_0.Valid model_adv320B0Span5p37_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_19_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_19 : tree_adv320B0Span5p37_19.Valid model_adv320B0Span5p37_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_19_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_19 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_19.orders model_adv320B0Span5p37_19.signs := by
    simpa only [model_adv320B0Span5p37_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_19.orders model_adv320B0Span5p37_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_19.orders model_adv320B0Span5p37_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_19.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_19.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_19.extra.bound := by
    simp only [model_adv320B0Span5p37_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_19.signs i (model_adv320B0Span5p37_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_19 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_19 valid_adv320B0Span5p37_19

private def model_adv320B0Span5p37_20 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 274647369703226539579955365266592008739604527188168646017255616551587667878440 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_20_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3185216778446186813812275642842572163010250223000462287456718743056570441306001180622253930758032189435655259663010120238733304344633175422109523785615499706189182679899346977606618531158242151355329638317528849271145342236513600904154648472576034 (-917157026722336667427/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_20 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p37_20_0

private theorem support_adv320B0Span5p37_20 : ∀ j, ((model_adv320B0Span5p37_20.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_20_0_valid : leaf_adv320B0Span5p37_20_0.Valid model_adv320B0Span5p37_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_20_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_20 : tree_adv320B0Span5p37_20.Valid model_adv320B0Span5p37_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_20_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_20 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_20.orders model_adv320B0Span5p37_20.signs := by
    simpa only [model_adv320B0Span5p37_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_20.orders model_adv320B0Span5p37_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_20.orders model_adv320B0Span5p37_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_20.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_20.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_20.extra.bound := by
    simp only [model_adv320B0Span5p37_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_20.signs i (model_adv320B0Span5p37_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_20 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_20 valid_adv320B0Span5p37_20

private def model_adv320B0Span5p37_21 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 159034051655914675740306777341620491336881445171512428080468705020459172788844 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3332602818712445310405202624555879594745487132485150220550379268547466443010502874917119349555972542264039802671791384389157179349898356722044685432578348432435264412151570267466461732395069135042732375876850945066006043037105737909053316654010402 (-959595632370540213/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_21 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p37_21_0

private theorem support_adv320B0Span5p37_21 : ∀ j, ((model_adv320B0Span5p37_21.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_21_0_valid : leaf_adv320B0Span5p37_21_0.Valid model_adv320B0Span5p37_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_21_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_21 : tree_adv320B0Span5p37_21.Valid model_adv320B0Span5p37_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_21_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_21 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_21.orders model_adv320B0Span5p37_21.signs := by
    simpa only [model_adv320B0Span5p37_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_21.orders model_adv320B0Span5p37_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_21.orders model_adv320B0Span5p37_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_21.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_21.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_21.extra.bound := by
    simp only [model_adv320B0Span5p37_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_21.signs i (model_adv320B0Span5p37_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_21 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_21 valid_adv320B0Span5p37_21

private def model_adv320B0Span5p37_22 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3308954861807824458942613871815617553243430452602559999178698578305490948822407201344198564008173976588491890921327914741180559724094001086921353720324131308534801733970254064169383310723360488420446390479456300342140228622409877418210205979639842 (-1937866514014131157539/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_22 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p37_22_0

private theorem support_adv320B0Span5p37_22 : ∀ j, ((model_adv320B0Span5p37_22.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_22_0_valid : leaf_adv320B0Span5p37_22_0.Valid model_adv320B0Span5p37_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_22_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_22 : tree_adv320B0Span5p37_22.Valid model_adv320B0Span5p37_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_22_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_22 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_22.orders model_adv320B0Span5p37_22.signs := by
    simpa only [model_adv320B0Span5p37_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_22.orders model_adv320B0Span5p37_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_22.orders model_adv320B0Span5p37_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_22.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_22.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_22.extra.bound := by
    simp only [model_adv320B0Span5p37_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_22.signs i (model_adv320B0Span5p37_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_22 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_22 valid_adv320B0Span5p37_22

private def model_adv320B0Span5p37_23 : ChartReplay 64 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 850984442222141796329395625655476730763986425102001221521315860803180820405305833860113998452656624949925482976778944742875225672931460181398842404033208430588664287407471524880096571081468798734803789814588 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_23_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 2608576006716719448648252442811847278911694223898875556217873932228647797679200666876586993729279593693952843886665323802173384646334154601183404807240325607185800574124827823451830354533360971052186063508405888600926754956667750877819004409520128 (-98909405083163553/25000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_23 : ChartTree 8 0 :=
  .leaf leaf_adv320B0Span5p37_23_0

private theorem support_adv320B0Span5p37_23 : ∀ j, ((model_adv320B0Span5p37_23.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_23_0_valid : leaf_adv320B0Span5p37_23_0.Valid model_adv320B0Span5p37_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_23_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_23 : tree_adv320B0Span5p37_23.Valid model_adv320B0Span5p37_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_23_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_23 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_23.orders model_adv320B0Span5p37_23.signs := by
    simpa only [model_adv320B0Span5p37_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_23.orders model_adv320B0Span5p37_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_23.orders model_adv320B0Span5p37_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_23.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_23.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_23.extra.bound := by
    simp only [model_adv320B0Span5p37_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_23.signs i (model_adv320B0Span5p37_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_23 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_23 valid_adv320B0Span5p37_23

private def model_adv320B0Span5p37_24 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 746375221795251275657274293120054586092986710966005406168938223022856251216280843433889189957580706056694775120691604667279092003981945407210908126971813883999777178232599098758364396796843186905434021795007876549270893744080465954 (-967880396041314483/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_24 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_24_0

private theorem support_adv320B0Span5p37_24 : ∀ j, ((model_adv320B0Span5p37_24.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_24_0_valid : leaf_adv320B0Span5p37_24_0.Valid model_adv320B0Span5p37_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_24_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_24 : tree_adv320B0Span5p37_24.Valid model_adv320B0Span5p37_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_24_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_24 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_24.orders model_adv320B0Span5p37_24.signs := by
    simpa only [model_adv320B0Span5p37_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_24.orders model_adv320B0Span5p37_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_24.orders model_adv320B0Span5p37_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_24.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_24.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_24.extra.bound := by
    simp only [model_adv320B0Span5p37_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_24.signs i (model_adv320B0Span5p37_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_24 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_24 valid_adv320B0Span5p37_24

private def model_adv320B0Span5p37_25 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_25_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 726827234148395084406951534323320475143348321997836861313530539904179611992545283837908440762711297165085617380161371871675082052150773954677958902282137461093494434812192472046457585910230054945442354259371515959513155333134368802 (-471265534673760279/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_25 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_25_0

private theorem support_adv320B0Span5p37_25 : ∀ j, ((model_adv320B0Span5p37_25.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_25_0_valid : leaf_adv320B0Span5p37_25_0.Valid model_adv320B0Span5p37_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_25_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_25 : tree_adv320B0Span5p37_25.Valid model_adv320B0Span5p37_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_25_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_25 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_25.orders model_adv320B0Span5p37_25.signs := by
    simpa only [model_adv320B0Span5p37_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_25.orders model_adv320B0Span5p37_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_25.orders model_adv320B0Span5p37_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_25.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_25.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_25.extra.bound := by
    simp only [model_adv320B0Span5p37_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_25.signs i (model_adv320B0Span5p37_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_25 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_25 valid_adv320B0Span5p37_25

private def model_adv320B0Span5p37_26 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 716663155845540993779182908167488860978201171622508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_26_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2994561497633275809928299275243367424476748378655891811293483885983669348526932777771812924702050781606340480194478678007228453161562992911934560781979107787512398813643244444431142117981738833153399608266676762165514490508487587148686351561035810 (-1917937313968520203299/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_26 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p37_26_0

private theorem support_adv320B0Span5p37_26 : ∀ j, ((model_adv320B0Span5p37_26.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_26_0_valid : leaf_adv320B0Span5p37_26_0.Valid model_adv320B0Span5p37_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_26) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_26_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_26 : tree_adv320B0Span5p37_26.Valid model_adv320B0Span5p37_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_26_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_26 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_26.orders model_adv320B0Span5p37_26.signs := by
    simpa only [model_adv320B0Span5p37_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_26.orders model_adv320B0Span5p37_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_26.orders model_adv320B0Span5p37_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_26.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_26.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_26.extra.bound := by
    simp only [model_adv320B0Span5p37_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_26.signs i (model_adv320B0Span5p37_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_26 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_26 valid_adv320B0Span5p37_26

private def model_adv320B0Span5p37_27 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 22021259816459640278161515240889158935627741534867433239047443561269327980633127952380109867932527214606 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p37_27_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2871230267339768837916893138209910886999368136361120690845518254089234173300430209168497993741298523158659200490007246080398515896661201015864553709272365281220377730421994337315045376664715754184643347341448025603391010771251864761249968180592640 (-1956172084228134058359/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p37_27 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p37_27_0

private theorem support_adv320B0Span5p37_27 : ∀ j, ((model_adv320B0Span5p37_27.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p37_27_0_valid : leaf_adv320B0Span5p37_27_0.Valid model_adv320B0Span5p37_27 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p37_27) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p37_27_0 (by decide +kernel)

private theorem valid_adv320B0Span5p37_27 : tree_adv320B0Span5p37_27.Valid model_adv320B0Span5p37_27 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p37_27_0_valid

theorem middlePrimal_replay_adv320B0Span5p37_27 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p37_27.orders model_adv320B0Span5p37_27.signs := by
    simpa only [model_adv320B0Span5p37_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p37_27.orders model_adv320B0Span5p37_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p37_27.orders model_adv320B0Span5p37_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p37_27.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p37_27.extra.eval (chartPoint p X)≤model_adv320B0Span5p37_27.extra.bound := by
    simp only [model_adv320B0Span5p37_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p37_27.signs i (model_adv320B0Span5p37_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p37_27 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p37_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p37_27 valid_adv320B0Span5p37_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 28) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 28 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 28 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p37_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_5 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_6 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_7 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_8 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_9 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_10 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_11 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_12 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_13 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_14 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_15 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_16 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_17 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_18 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_19 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_20 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_21 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_22 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_23 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_24 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_25 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_26 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p37_27 p ha hb X h

#print axioms solution
