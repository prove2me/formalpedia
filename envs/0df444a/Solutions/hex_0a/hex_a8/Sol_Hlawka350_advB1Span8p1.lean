-- Prove2me | solution 1 for Hlawka350.advB1Span8p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:53:27.490145+00:00
-- url     : https://prove2.me/submissions/488ad85c-775d-444e-a7a8-a1aec4993f7b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_0_valid : cap_adv350B1Span8_1_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_1_valid : cap_adv350B1Span8_1_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_2_valid : cap_adv350B1Span8_1_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_3_valid : cap_adv350B1Span8_1_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_4_valid : cap_adv350B1Span8_1_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_5_valid : cap_adv350B1Span8_1_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_6_valid : cap_adv350B1Span8_1_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_1_7_valid : cap_adv350B1Span8_1_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_1_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_1 : ChartReplay 64 90 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 66732808494659139168140330083771956452431812223388967562168581271729501593708842556594611157887665963694284402350924094705457693156836963113428289517481293147271385097366943219310992919868245866064180155438726230673200230883010627764241536404493492343365184454337431941632376781118452532442722140380409881773911435877928654547013199133991536295787476719335965259389562102676384639500954352249142133213644091924709294864715203068373673327820604761519697912623074143287819989910716990745715597968083249101889650832577477238565156014985480945343230085241594723688840686913907957275613499492961186171415440556832778407036941581657018095582307650907521109264533807899141380699746297157801967729250997592228583253142256182078366516010877596593308882047367974456828657395925132396695919384376110708322531984029857865805158082969423579026838269299648308457447396333702017574990658474970593457881274951024794471477684496514532529599949991232117194774234525796176306645186544306607444915857398620617760887806943736760940351171688282426573729673987612759797739406509000358867534669919774285725720956161692613662051447968133272082250365875067749910707415484671987470094872813641846130348075143398865061195527653561624342501358164180999685248298816843078096729806418327900048187744797678520680399749211354553934431147228488413843170207206982512602559513974555167051683255891208833112140256091002841080551354236394930880732213187288337093491231327862622199618329626214692407548716579945738872603022519729729787245085938884526314459162367698002991223599002742131722569382191865129245193584287781992077313047930141986292934885859775453521038435899835471242561222018443694982610267227225281563679347499676127976932069355457230330378542987530624636504752150474959956615820821908732971519960231299599717202823865416692285166889608661635637814939098743175716476066329402516452491613190090070376044578467335983310913832877128706362201729552712477900362153570950167636554401881625219947365899385165204443200138345214775812325339879415323590944284301632175836574036840578505252061885726010408213262978024914427536739924566747692796402780306441914450731580960169985430959767588494324966381197818497031160864416709172447523539586919870963842511670720983827779971614542119313787093164713304858810380718434778785717429250296522690523276340665566485780862228 j.val
  caps := ![cap_adv350B1Span8_1_0,cap_adv350B1Span8_1_1,cap_adv350B1Span8_1_2,cap_adv350B1Span8_1_3,cap_adv350B1Span8_1_4,cap_adv350B1Span8_1_5,cap_adv350B1Span8_1_6,cap_adv350B1Span8_1_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_1_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 374446284283586429383223323911839735947403310016769210979499878180750452224305875090354156246757482883783866941469156283857951133110329105725253012115381113592241723698496199525544698675695681216211910543119204809372153634967350153098457821659392 (-94629086894351150661/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 458271586769859189979718727374833948225909686670502619775040069340971842688682918940576363047566982405688883496154413284704125947921119012123805981423970578516522214830812310363365004453489832723116753432378483908443132815220843971001665202970880 (-91135653512054232303/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1434730098371332452039413629125529552715584318305361998694354403721376774984244548594926359667768086721220588919049754918784135911234725426504649411583659930566243397307710764605747000953280218062324866778219973122883767305198487202366205823754496 (-2352914547159621203913/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 333829220430679942359025106187295904588321234242853671520905958435375171315223113426255318959318532472440429047058275430378346868438495844615390449647174120763808465360187988558139328997753038618457926633835281586366812944747920304312639081406593 (-2354592305966706031449/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 326167020674015974996542149535575740071578821295232216910880183807889526793431279980853640984235324155701862151051842497903025060735451469923994436327701655607048626912255479202834050472660147006355432091377116908399249849055272690167195070554368 (-47062954192664599371/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 367552000157822273156855115150998883305132561016994739517192479180661067808741419057254956622011229388274966856042468539009868723620963986832751769261537019160870498572036209892093179612631485140512823367230629896132501714623409993777594200219777 (-145369905400458625341/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1249942618165492522326325652874071612275094257359379148328104111397920629328094039206710368827935513228456952751053361565228766275333928891222191503484652133344999665380012518618778345038649914255657465471528037241406612630971628221319187391414528 (-46276817817541844649/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1588172519027841991062145598303485619378991557603863883792659884629305425760428920616047490442388720193506317596658940705696300666372724857531009806006645420058320350985009837461613064481505765364185127798099098701755691728132067901644682370539649 (-1823675689011711/400000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1541014315344799196713207621953851412826953618804879393003025155405788432009177331409277667429323938350010468359712033367848498789888489073406506537213012505157498822086253393002647158705130120134893642756482032512282218743737571300833565178167557 (-94095679835299073061/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 708991013200651314662077956501750313984675103758999457892693173909451643846184256115856693158822388056709196522403996352876178568952517685121910374601843632156169738509606567030846185154264638492192484676225292436104511638105956343409029962367237 (-92371947580560410961/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1136880520802591688379238432392064409918467342729472558227698916301338133171416249169811848086528914003071235284709611687815342765502804747468403744294386487300901232407147598091250909201420011177770861868106724371598199320743773992928676335436037 (-2350953172126413958593/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 791926057619340068326081017858528467335149306040719030326080529311585658885270936141963222264690104297450017793061337322456362314923687518324393203141140806847741974105017449606277168174657021509933731128787755343918727647837508139939573378785541 (-2366519161601832723117/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1463946342219103772735263492303344260532442611546827905688031120533286544093017632194611270528681756075776412261810040593323883084504893249987112664090655099951403291481246512202615820045882954914252853174138569493609337201880856819787897539764483 (-37005507223978799871/7812500000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 998091218143924496420363872991745883417263257351645847553896717158182095879190804337640790558689015750513477398473952377647265824085511944823435722771998214167507627268750310076052897088921149908451255411362127009403425413126098486572071554683139 (-94543149258621908373/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_14 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 947601090998951966539041032420397351097427754105321808300412881186046115471819821621974565690486896284342354704108605691927752264013345352528784197531917245183418515339072768770042692657437776804181611523773400195142907767760396806836314974552323 (-591617423429316337071/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_15 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2064062822495985759692712254938588506572816987888709439158162390905870041190214221515254597838206932137155351734359294836623192498539032419632347311204420828923813470875730109624944941938077222784423054457442921303184432420723976362524727610278149 (-23281916903133553779/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_16 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1752456766495174643973895710297987935138912026862187498641892867431165599360951090380625724608424678974724873339064620569936299705903381117296056483642499600756485205126002423908744797533158234160235863001450710247491111805825393866349270163095813 (-2329663102681292298597/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_17 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1421514744938649660471719406193575839859006936723684512381484459334042780316952755890088822923429160725127943751188479271079095643049912299473777420758374660259466331806450810939491070107070417886695567302113291974702656360018853335548548045963523 (-23384836513048467/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_18 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 671745359957644168165412537578202619122426560196502796783863982863995397113985691820821915251121553942971089663078456990184121777247319181886494238434364836347597255562035365001218636604673208142185714651877403982879079127348262956637337654755587 (-2348230169998984274427/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_19 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 320762594976167108187144321063156253058128313780377348771451740113265303902183899356933316829442722391228459797116593260471722863980919015807435277108624686153393459822428560912324495905484781048845346066795061540423407166796610148579993013641477 (-236801706918055755183/50000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_20 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 441394920381033964632642381992808912564467802142799474962862451015278284587028836142877983251028623453145734648779939554035913783426626026937755756683556298534949393962825605835653475682006476789858211305343396182257292892784567712643572476137731 (-290561464808772039669/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_1_21 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 406824938163876133008365754309874621720038770938661937784716318460557036490669292488701206071409281759981923190786523768142567858030926374684942604351934146432033754369588625979022070369886759609970724776794662558268386250342699492796983361077507 (-581251410553996930599/125000000000000000000:ℚ) true)

private def tree_adv350B1Span8_1 : ChartTree 90 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B1Span8_1_0)
          (.split 1 false
            (.leaf leaf_adv350B1Span8_1_1)
            (.leaf leaf_adv350B1Span8_1_2)))
        (.leaf leaf_adv350B1Span8_1_3))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B1Span8_1_4)
          (.leaf leaf_adv350B1Span8_1_5))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_1_6)
          (.leaf leaf_adv350B1Span8_1_7))))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_adv350B1Span8_1_8)
            (.leaf leaf_adv350B1Span8_1_9))
          (.split 1 true
            (.leaf leaf_adv350B1Span8_1_10)
            (.leaf leaf_adv350B1Span8_1_11)))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350B1Span8_1_12)
            (.leaf leaf_adv350B1Span8_1_13))
          (.leaf leaf_adv350B1Span8_1_14)))
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350B1Span8_1_15)
            (.leaf leaf_adv350B1Span8_1_16))
          (.split 2 false
            (.leaf leaf_adv350B1Span8_1_17)
            (.leaf leaf_adv350B1Span8_1_18)))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_1_19)
          (.split 2 false
            (.leaf leaf_adv350B1Span8_1_20)
            (.leaf leaf_adv350B1Span8_1_21)))))

private theorem support_adv350B1Span8_1 : ∀ j, ((model_adv350B1Span8_1.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_1_0_valid : leaf_adv350B1Span8_1_0.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_adv350B1Span8_1_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_1_valid : leaf_adv350B1Span8_1_1.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv350B1Span8_1_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_2_valid : leaf_adv350B1Span8_1_2.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_adv350B1Span8_1_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_3_valid : leaf_adv350B1Span8_1_3.Valid model_adv350B1Span8_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B1Span8_1_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_4_valid : leaf_adv350B1Span8_1_4.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) leaf_adv350B1Span8_1_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_5_valid : leaf_adv350B1Span8_1_5.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_1_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_6_valid : leaf_adv350B1Span8_1_6.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_adv350B1Span8_1_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_7_valid : leaf_adv350B1Span8_1_7.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv350B1Span8_1_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_8_valid : leaf_adv350B1Span8_1_8.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350B1Span8_1_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_9_valid : leaf_adv350B1Span8_1_9.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350B1Span8_1_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_10_valid : leaf_adv350B1Span8_1_10.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B1Span8_1_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_11_valid : leaf_adv350B1Span8_1_11.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv350B1Span8_1_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_12_valid : leaf_adv350B1Span8_1_12.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_adv350B1Span8_1_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_13_valid : leaf_adv350B1Span8_1_13.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_1_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_14_valid : leaf_adv350B1Span8_1_14.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_1_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_15_valid : leaf_adv350B1Span8_1_15.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_adv350B1Span8_1_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_16_valid : leaf_adv350B1Span8_1_16.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B1Span8_1_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_17_valid : leaf_adv350B1Span8_1_17.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_1_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_18_valid : leaf_adv350B1Span8_1_18.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_1_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_19_valid : leaf_adv350B1Span8_1_19.Valid model_adv350B1Span8_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_adv350B1Span8_1_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_20_valid : leaf_adv350B1Span8_1_20.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_1_20 (by decide +kernel)
private theorem leaf_adv350B1Span8_1_21_valid : leaf_adv350B1Span8_1_21.Valid model_adv350B1Span8_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_1_21 (by decide +kernel)

private theorem valid_adv350B1Span8_1 : tree_adv350B1Span8_1.Valid model_adv350B1Span8_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_1_0_valid,⟨leaf_adv350B1Span8_1_1_valid,leaf_adv350B1Span8_1_2_valid⟩⟩,leaf_adv350B1Span8_1_3_valid⟩,⟨⟨leaf_adv350B1Span8_1_4_valid,leaf_adv350B1Span8_1_5_valid⟩,⟨leaf_adv350B1Span8_1_6_valid,leaf_adv350B1Span8_1_7_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B1Span8_1_8_valid,leaf_adv350B1Span8_1_9_valid⟩,⟨leaf_adv350B1Span8_1_10_valid,leaf_adv350B1Span8_1_11_valid⟩⟩,⟨⟨leaf_adv350B1Span8_1_12_valid,leaf_adv350B1Span8_1_13_valid⟩,leaf_adv350B1Span8_1_14_valid⟩⟩,⟨⟨⟨leaf_adv350B1Span8_1_15_valid,leaf_adv350B1Span8_1_16_valid⟩,⟨leaf_adv350B1Span8_1_17_valid,leaf_adv350B1Span8_1_18_valid⟩⟩,⟨leaf_adv350B1Span8_1_19_valid,⟨leaf_adv350B1Span8_1_20_valid,leaf_adv350B1Span8_1_21_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_1 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_1.orders model_adv350B1Span8_1.signs := by
    simpa only [model_adv350B1Span8_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_1.orders model_adv350B1Span8_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_1.orders model_adv350B1Span8_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_1.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_1_0_valid
    · exact cap_adv350B1Span8_1_1_valid
    · exact cap_adv350B1Span8_1_2_valid
    · exact cap_adv350B1Span8_1_3_valid
    · exact cap_adv350B1Span8_1_4_valid
    · exact cap_adv350B1Span8_1_5_valid
    · exact cap_adv350B1Span8_1_6_valid
    · exact cap_adv350B1Span8_1_7_valid
  have hExtra : model_adv350B1Span8_1.extra.eval (chartPoint p X)≤model_adv350B1Span8_1.extra.bound := by
    simp only [model_adv350B1Span8_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_1.signs i (model_adv350B1Span8_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_1 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_1 valid_adv350B1Span8_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_1 p ha hb X h

#print axioms solution
