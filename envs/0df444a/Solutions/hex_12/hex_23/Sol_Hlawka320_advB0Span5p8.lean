-- Prove2me | solution 1 for Hlawka320.advB0Span5p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:09:28.355428+00:00
-- url     : https://prove2.me/submissions/25feceff-7b29-4789-ab40-353f591dad57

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
private def cap_adv320B0Span5p8_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_0_valid : cap_adv320B0Span5p8_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_1_valid : cap_adv320B0Span5p8_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_2_valid : cap_adv320B0Span5p8_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_3_valid : cap_adv320B0Span5p8_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_4_valid : cap_adv320B0Span5p8_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_5_valid : cap_adv320B0Span5p8_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p8_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p8_0_6_valid : cap_adv320B0Span5p8_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p8_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p8_0 : ChartReplay 64 40 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1621329014663019065325466828753533225698543561748459407472690343232690742693989774390303904804744842985302156798759604782924250110623528354983317768291666781488562382122102298519528980273975589666100289058469301334059383627195046863080234689849496909729175969631140925711280846323164815358159948652797578711799102827394768955010487248628675990662965526877034024275187394155955085641235107340106032450214501778653091307274426898741111633625021983477548082051458933183402709174077317881596653605144321317046309663902333210285653357399759741415584044136730674259319829157868381361822293307164601042095368537448427485015667480375810252671203591142696659946206502581072638018039949075375304170602107792206710122286829562391575388809358671749566562363491170544419639140331104365682196480344838320008983712352517209523179085143008349598730915775119981825709194156773458608258423450057906407865943541355801530155226541251499400053532212251494065010000158010052614739980978995711105762267435547198612576786914483359630107359336410630508310595622 j.val
  caps := ![cap_adv320B0Span5p8_0_0,cap_adv320B0Span5p8_0_1,cap_adv320B0Span5p8_0_2,cap_adv320B0Span5p8_0_3,cap_adv320B0Span5p8_0_4,cap_adv320B0Span5p8_0_5,cap_adv320B0Span5p8_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p8_0_0 : ReplayLeaf 40 7 := (decodeReplayLeaf 12 10112840405950280987746904908810444258407663365375857089516598910473480796636920106175738228104927000466801632230448257532133836818917246905187358700062174029553182393356896372404191488 (-30876721720148213547/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_1 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1292112339597869239564775348460866859035752174734178152829771069085236133468488071237058111575515709619001403561551731914453112682369381003168589289996824107793135937617596910547525057816007674377620006540336231822965374562923717154145220086972546 (-1917516117528039832017/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_2 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1174606323178629379222823204487741236700707553424138865290071147398418974477815354489254090579874711766817144742289721650679292185244132506727714627149328640111659741336624178989190413148571700341404602148182277382715906928061662262173298074956035 (-198404112142920617061/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_3 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 740374518020696661405673372988878381666311836643251097279683956502805792758515144773113115462275632797391390951002255116846347332088012831154971055786887851772305400561767975037024644020942918145638658673743949715405185434505219682807487004156034 (-123983549052388449603/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_4 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1820342779559068556018635648217086231635814920478485436836900976500849255627617000757678057592781143635733762022690584615721136210804491221941551396146817624489293431008951992329119528207729917329533689270925453231217742566959343567323999716966656 (-24113787173182015431/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_5 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1339024217450864505361247521288833374448840262298646748513067657550714316129968523434277447708873725976957992468230955594420691474983676108598526882514705303403199832824629210616279021060180032906277477379088239070814253490049401435801557124669570 (-1954362337988027604369/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_6 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 747961390051813711498859071523735523579238413231952537252798253324690172627812050859431352949212155321556796200168735402203639895448220066603377677899763892991962513757546858123629495212042229349957398854783153825938163362180958678517628811726978 (-396748591298638599981/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_7 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1798322130739247888167880350083259266828836371000165591517383650694464579350452237002808943656159010850525566457379035263246736257010100236394124347757294011039305227264307915982711383772876005049471412534231926527628196743676864710163218228248837 (-1932121832858927691279/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_8 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1433134385214296351976441772773365972572689750393140031144590182803547774029831619944628012517223308985616651481298213303092676320144918599592981573713210391497946885109097705360047701714887557164279570888967866448332068403478354353087656080146694 (-1954405941790378083567/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_9 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 714229233429375216745176075504190721881936521726776759552228256582306884571169276667970289640372482290355011337808508021219970847103808577883392281050025422708182923331506083471422548054926042926080604236557242383329691504296402877179015263170822 (-248309103185918908407/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p8_0_10 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 1764844661011828387237741873177645303327887759695971433102449530506729880726856172051767614517544881941845943043668589341223329690063140930842501349355943015706311409038356441695118395837944855204220522045856698792764567021582008104274309117837574 (-1988944656514430916429/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p8_0 : ChartTree 40 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B0Span5p8_0_0)
          (.leaf leaf_adv320B0Span5p8_0_1))
        (.leaf leaf_adv320B0Span5p8_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p8_0_3)
          (.leaf leaf_adv320B0Span5p8_0_4))
        (.leaf leaf_adv320B0Span5p8_0_5)))
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B0Span5p8_0_6)
          (.leaf leaf_adv320B0Span5p8_0_7))
        (.leaf leaf_adv320B0Span5p8_0_8))
      (.split 1 true
        (.leaf leaf_adv320B0Span5p8_0_9)
        (.leaf leaf_adv320B0Span5p8_0_10)))

private theorem support_adv320B0Span5p8_0 : ∀ j, ((model_adv320B0Span5p8_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p8_0_0_valid : leaf_adv320B0Span5p8_0_0.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span5p8_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_1_valid : leaf_adv320B0Span5p8_0_1.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p8_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_2_valid : leaf_adv320B0Span5p8_0_2.Valid model_adv320B0Span5p8_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p8_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_3_valid : leaf_adv320B0Span5p8_0_3.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p8_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_4_valid : leaf_adv320B0Span5p8_0_4.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p8_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_5_valid : leaf_adv320B0Span5p8_0_5.Valid model_adv320B0Span5p8_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv320B0Span5p8_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_6_valid : leaf_adv320B0Span5p8_0_6.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span5p8_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_7_valid : leaf_adv320B0Span5p8_0_7.Valid model_adv320B0Span5p8_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p8_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_8_valid : leaf_adv320B0Span5p8_0_8.Valid model_adv320B0Span5p8_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p8_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_9_valid : leaf_adv320B0Span5p8_0_9.Valid model_adv320B0Span5p8_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p8_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p8_0_10_valid : leaf_adv320B0Span5p8_0_10.Valid model_adv320B0Span5p8_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p8_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p8_0_10 (by decide +kernel)

private theorem valid_adv320B0Span5p8_0 : tree_adv320B0Span5p8_0.Valid model_adv320B0Span5p8_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p8_0_0_valid,leaf_adv320B0Span5p8_0_1_valid⟩,leaf_adv320B0Span5p8_0_2_valid⟩,⟨⟨leaf_adv320B0Span5p8_0_3_valid,leaf_adv320B0Span5p8_0_4_valid⟩,leaf_adv320B0Span5p8_0_5_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p8_0_6_valid,leaf_adv320B0Span5p8_0_7_valid⟩,leaf_adv320B0Span5p8_0_8_valid⟩,⟨leaf_adv320B0Span5p8_0_9_valid,leaf_adv320B0Span5p8_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p8_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p8_0.orders model_adv320B0Span5p8_0.signs := by
    simpa only [model_adv320B0Span5p8_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p8_0.orders model_adv320B0Span5p8_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p8_0.orders model_adv320B0Span5p8_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p8_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p8_0_0_valid
    · exact cap_adv320B0Span5p8_0_1_valid
    · exact cap_adv320B0Span5p8_0_2_valid
    · exact cap_adv320B0Span5p8_0_3_valid
    · exact cap_adv320B0Span5p8_0_4_valid
    · exact cap_adv320B0Span5p8_0_5_valid
    · exact cap_adv320B0Span5p8_0_6_valid
  have hExtra : model_adv320B0Span5p8_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p8_0.extra.bound := by
    simp only [model_adv320B0Span5p8_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p8_0.signs i (model_adv320B0Span5p8_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p8_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p8_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p8_0 valid_adv320B0Span5p8_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p8_0 p ha hb X h

#print axioms solution
