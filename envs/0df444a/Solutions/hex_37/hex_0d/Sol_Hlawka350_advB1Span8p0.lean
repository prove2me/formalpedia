-- Prove2me | solution 1 for Hlawka350.advB1Span8p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:50:51.32037+00:00
-- url     : https://prove2.me/submissions/057726ae-e6a1-4bf4-aeb8-4a1afc920a18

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
private def cap_adv350B1Span8_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_0_valid : cap_adv350B1Span8_0_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_1_valid : cap_adv350B1Span8_0_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_2_valid : cap_adv350B1Span8_0_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_3_valid : cap_adv350B1Span8_0_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_4_valid : cap_adv350B1Span8_0_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_5_valid : cap_adv350B1Span8_0_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_6_valid : cap_adv350B1Span8_0_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_0_7_valid : cap_adv350B1Span8_0_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_0_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_0 : ChartReplay 64 73 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 142057684503600552366246535411488384175292356029469989147034269787376316445274731908847697115453218812058134609446586061245299087226737514240892727410650369082947406539243679808241701625687979478506969030184876721066225215019477341069827044821575738653731909395952392576882848647544585955246866097862410839973247353899287174545152672824448619852873662924465061538267481521801828133169949955843039561543275130176783001369085213978736642802327773661084694499715669210248628234780276328254215386249626696429929751497930097748565941917723054851396230014051290177719211296777429056965433960021366309956244519149127166492510721646725316889944734080021497723283876636086523703659780912931375832448479595602093725223729948055849664984125216548567290189708665778634287493921396369127435153518484526250684143979433825498394046737065612203280738678061684701201380502669352281633938751824530868742220904684349140926594105680714271252983164561785180823209849324698016623579690250643808293300050675030218622520012609036702096908710256768606841210956762777387358621762213791193201355879857954469119192480154421316636508744852293496186708557707652911435064623611616245875050063114515222978813730028127847703534847893202314032663250766323133418652800113658669425601494641851268580391616972438332235005659089666698302503207439138905476816453052029731879940653789702048049377259722369781558465598292418707445928080374160384555501889516575510197106317282607780946203085961444577499216018466686219327130284107789143781855960947700488920402705033653393477301759553365619498215804584175698204295046937582377973518649152609909616175082990356484681146771508489233086113242658158854152970018527775190197347755454082230053567059644635938132337698448505315443289947504925383134015194011002755153789933755646506273371737744665154680248267238786869129539517022606505926186720667894971540652719553692827662891196774731842 j.val
  caps := ![cap_adv350B1Span8_0_0,cap_adv350B1Span8_0_1,cap_adv350B1Span8_0_2,cap_adv350B1Span8_0_3,cap_adv350B1Span8_0_4,cap_adv350B1Span8_0_5,cap_adv350B1Span8_0_6,cap_adv350B1Span8_0_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_0_0 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 435005009034482076305251303082809614936090172978886821132806910813122686489842504464225286836548332176058841585519101516020618264535549478670338283956724728312808352848833602195021779429920120937490025280846986140197239819343478854934514712445184 (-47209738182045149127/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_1 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 714119133050438663061825447850736592208049510697347176556211348730714121823328847767671068256135641211382948485802982655270408759309262662507395723810052661849402682745596195360107572989345451666912127783955677451506129826689987615970593435136256 (-92890958985563591853/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_2 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1299901752567383806109174691712741171405154399636366206697606794744781808560878850735450198069882388263904180623034933461748975869345926038689343911472055541758447491271097127087998776605510472145231338798115708414745320536916395993218499793658116 (-47380651413365709/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_3 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 2492092254213290640548195746538991885490817056463112043078070494102646592686298577456275800228338399630444701560458712506387773254862079345713885908794319616524117297477205922836551013825285808052628978761792663443508154960498944994562471245529218 (-89893733266610217549/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_4 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 545944646147079471536759622733009804263876105948260576561786955467008914790231077639786565818382868733998544663229687442151588667068453979579447422210436599897862916630366203949579006946508211837585600777613301052509621413411406493672596151591168 (-2355696475958016464499/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_5 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1378990863380321131918705177942417980294396654852491992138101570773259470784339185289104567765537513008076073518008641362401201486122995171328015963287619778397775235359108926332576824390720398477090419868447058490811904090000309227886462974705924 (-586984416607677231807/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_6 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 741972314932244252771785340432358609627833368834608615736357447467567205244095296977770105505018007542089799088818915065631967147880487652804490181269687226759828294043516697389081361227472412734718154563982015379973779898024603558289467342028934 (-46395141552511851/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_7 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 499340669069906921193119465375082727901727877471865235706143918469532308679494824078835891390938171082605787792156106832568178880742111618341808655271887851944015945700654218180583761454009900849775038854577342290906554541029154279756130695197185 (-593495789957056976913/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_8 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 480507357195934239765537507375824397216358839115273499274425162116842010271839310349811138874275697210111227595191377343320072647886081742207139112488471679744644820845242779952240818600883194433172372768383462323027343111000659486975049569190021 (-582290078831767483173/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_9 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 680721783683937656648018180686735962031591989745136929278006942780464571896626261739948879752941486073506470314281699612012302715584564129871306387105418201898582568828840566741299904880536945234236329482129344868410568551831146071541894708789765 (-1172448293385740085183/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_10 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 736445781220093345680532682033597950348982065146049842823455198181256518881922700449686304643813286526702360146227489584004617608636238391836724082322927825345926885763528173141743915685909966974785056593949662927337508096178019387961649616278021 (-47077329506065040229/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_11 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1471240498835389559985158709879412742198874737047184125713044573501840128002605949357476365238740742478464250130861014653591835092959707281754709300215237195653065384990855682430685434221819364712034508593082664116948546035367407544004104999379074 (-1170775778327622099381/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_12 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 804767559445949185620455415510468524048884277373885238581595873479908027048403970349383781651042126563750209080061757440130749337726905824906614480083913149873305018431268166841456641965955285893540891484960014246799087984976311408480785315774982 (-47484168251981060553/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_13 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 588872229094841996967314291520073026251120553941617568011846056610595317572402406604205575919262371286786923228335675953622776737244327391355127063722541268095726254028629967554222512065973438531558128286313447233992639194518200264096445834441221 (-116969583576121457751/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_14 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 774072240599853163153804351899540274451248006623283446177591108972619939661052144626096993613576119752145645269836940028646665670360651766632974838837053987577070780233698694275937330387061654064056738873336334307187691093526736395277342194516485 (-295315759546469047671/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_15 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1493419122294020629119568298117702442152338254118773935637503871282446913777435826545147270793801696377530668957218917151175430725426633858163257261036763044709912149520876058554150579217622611242385449656105166755649131776314798489876033224216839 (-46539824119860243/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_0_16 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 551449508812323398486210892958589179837550395815757884764863026461751938430790933672174425958650522017137625030605317304874652113216392224512827607109181452635385801970727821959241209545549214736057787121156033356288760363779750704125854312051206 (-1187888309507005787877/250000000000000000000:ℚ) true)

private def tree_adv350B1Span8_0 : ChartTree 73 8 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B1Span8_0_0)
          (.leaf leaf_adv350B1Span8_0_1))
        (.split 1 true
          (.leaf leaf_adv350B1Span8_0_2)
          (.leaf leaf_adv350B1Span8_0_3)))
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B1Span8_0_4)
            (.leaf leaf_adv350B1Span8_0_5))
          (.leaf leaf_adv350B1Span8_0_6))
        (.split 1 true
          (.leaf leaf_adv350B1Span8_0_7)
          (.leaf leaf_adv350B1Span8_0_8))))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350B1Span8_0_9)
          (.leaf leaf_adv350B1Span8_0_10))
        (.split 2 false
          (.leaf leaf_adv350B1Span8_0_11)
          (.leaf leaf_adv350B1Span8_0_12)))
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350B1Span8_0_13)
          (.leaf leaf_adv350B1Span8_0_14))
        (.split 2 false
          (.leaf leaf_adv350B1Span8_0_15)
          (.leaf leaf_adv350B1Span8_0_16))))

private theorem support_adv350B1Span8_0 : ∀ j, ((model_adv350B1Span8_0.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_0_0_valid : leaf_adv350B1Span8_0_0.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B1Span8_0_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_1_valid : leaf_adv350B1Span8_0_1.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_0_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_2_valid : leaf_adv350B1Span8_0_2.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false) leaf_adv350B1Span8_0_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_3_valid : leaf_adv350B1Span8_0_3.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) leaf_adv350B1Span8_0_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_4_valid : leaf_adv350B1Span8_0_4.Valid model_adv350B1Span8_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B1Span8_0_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_5_valid : leaf_adv350B1Span8_0_5.Valid model_adv350B1Span8_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_0_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_6_valid : leaf_adv350B1Span8_0_6.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_0_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_7_valid : leaf_adv350B1Span8_0_7.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B1Span8_0_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_8_valid : leaf_adv350B1Span8_0_8.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B1Span8_0_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_9_valid : leaf_adv350B1Span8_0_9.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv350B1Span8_0_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_10_valid : leaf_adv350B1Span8_0_10.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_0_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_11_valid : leaf_adv350B1Span8_0_11.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_adv350B1Span8_0_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_12_valid : leaf_adv350B1Span8_0_12.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_adv350B1Span8_0_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_13_valid : leaf_adv350B1Span8_0_13.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false) leaf_adv350B1Span8_0_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_14_valid : leaf_adv350B1Span8_0_14.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_0_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_15_valid : leaf_adv350B1Span8_0_15.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false) leaf_adv350B1Span8_0_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_0_16_valid : leaf_adv350B1Span8_0_16.Valid model_adv350B1Span8_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true) leaf_adv350B1Span8_0_16 (by decide +kernel)

private theorem valid_adv350B1Span8_0 : tree_adv350B1Span8_0.Valid model_adv350B1Span8_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_0_0_valid,leaf_adv350B1Span8_0_1_valid⟩,⟨leaf_adv350B1Span8_0_2_valid,leaf_adv350B1Span8_0_3_valid⟩⟩,⟨⟨⟨leaf_adv350B1Span8_0_4_valid,leaf_adv350B1Span8_0_5_valid⟩,leaf_adv350B1Span8_0_6_valid⟩,⟨leaf_adv350B1Span8_0_7_valid,leaf_adv350B1Span8_0_8_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B1Span8_0_9_valid,leaf_adv350B1Span8_0_10_valid⟩,⟨leaf_adv350B1Span8_0_11_valid,leaf_adv350B1Span8_0_12_valid⟩⟩,⟨⟨leaf_adv350B1Span8_0_13_valid,leaf_adv350B1Span8_0_14_valid⟩,⟨leaf_adv350B1Span8_0_15_valid,leaf_adv350B1Span8_0_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_0 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_0.orders model_adv350B1Span8_0.signs := by
    simpa only [model_adv350B1Span8_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_0.orders model_adv350B1Span8_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_0.orders model_adv350B1Span8_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_0.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_0_0_valid
    · exact cap_adv350B1Span8_0_1_valid
    · exact cap_adv350B1Span8_0_2_valid
    · exact cap_adv350B1Span8_0_3_valid
    · exact cap_adv350B1Span8_0_4_valid
    · exact cap_adv350B1Span8_0_5_valid
    · exact cap_adv350B1Span8_0_6_valid
    · exact cap_adv350B1Span8_0_7_valid
  have hExtra : model_adv350B1Span8_0.extra.eval (chartPoint p X)≤model_adv350B1Span8_0.extra.bound := by
    simp only [model_adv350B1Span8_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_0.signs i (model_adv350B1Span8_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_0 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_0 valid_adv350B1Span8_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_0 p ha hb X h

#print axioms solution
