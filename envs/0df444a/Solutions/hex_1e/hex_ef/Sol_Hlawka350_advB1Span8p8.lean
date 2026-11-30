-- Prove2me | solution 1 for Hlawka350.advB1Span8p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:58:06.889132+00:00
-- url     : https://prove2.me/submissions/f575530d-44c8-4685-a1f5-8c7319228b87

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
private def cap_adv350B1Span8_8_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_0_valid : cap_adv350B1Span8_8_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_1_valid : cap_adv350B1Span8_8_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_2_valid : cap_adv350B1Span8_8_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_3_valid : cap_adv350B1Span8_8_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_4_valid : cap_adv350B1Span8_8_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_5_valid : cap_adv350B1Span8_8_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_6_valid : cap_adv350B1Span8_8_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_7_valid : cap_adv350B1Span8_8_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_7) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_8_valid : cap_adv350B1Span8_8_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_8) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_9_valid : cap_adv350B1Span8_8_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_9) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_10_valid : cap_adv350B1Span8_8_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_10) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_8_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_8_11_valid : cap_adv350B1Span8_8_11.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_8_11) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_8 : ChartReplay 64 116 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 477379831487814430031375085430531908889089812399779734402086106598933495787683134476294532975583371816103141656428289641717261715732260191436536442872731820535767001558043427036664369233936899142786853723051125573166348652342610822034871728654721973284236824836084460445576360145548009363965615147726258726259258714964720274849849997027471936902583057221424344429988449930270152621174777674851640090043448652754143785636591379653208870464582447055082425898135900044866435307989219778941116086670692253172061542279717825338492988820442306191709292884954105349017473874238618317143141438797261440694811821819042909893040202200735655130399672731508758041933403949406925124005833283226078627209220554245121272592697009183478633272766548979677204614880002495128100836605162758144341584172352185794091491574293651334246743246541641080263934524323222404754537001847891851267940095079033543391065280993834770864908484816048793388563055100668790025537880274621319388692687438000885559696627569718894394112368029530996777963151550064619528836749647951677665479103968770598366279586459852017398717050350961324615440069718351898753312264416356008488291868585180994870968945261884352588526812075092382484918772496147896784255734900761443465032021118526354832506394008994823235375477550556466593594466069508111709921621616597604411625451410323720459017776286294957915941168309742471069148608555371140995587761894456990641248163099896477442321120176009208548154205739878961420381919227233558765168826585321783836644873193453012759628278529947528649831769967159001111226689606801193697035318844681044787290249685208490525115558774716903699150950644555483613662539033134116892505379980001631175679481104513199805511727830797743946716310383787438366592767297461260248426059914758119805730361490919379313141815773005712543022313827017839027227493193923053772421468892994000696587203438573344631972930461650821869498758954183208313616429145651291859205832126592761197765330621086223761871506143686682087664136463607901976245459178823292476740038187769539175695460179626699888240407998988782497246087534369998942162863818104028442441133738970189470662916399246648061193958069582826163568377246968581500450435784596822173814543048106080099734354882146715190477100092509137749843968801905384172055033404541277172576664478419104299463630757507859812443340566461670445122235803299796663905579240864617156002072602196255101207795376697043185127762360610591341872007428812669675681410634832182716189357389939267048200967389148930542273417298926066361783471519918856384435783472497708902888244534613609891866718595882696845953460928820856689986875976001885076289141179119735108268107055486516480496091243399154423075088870259067108877991365943116126240501198462752473705776878826236239073495409748426852920471031352358109288745201375886855783218789578956674636873200801474584584466948654787475880525097606912855060720527088877989882182122365129783931774189459309978693166579437891048137026616090531306930547751763405864281187926706 j.val
  caps := ![cap_adv350B1Span8_8_0,cap_adv350B1Span8_8_1,cap_adv350B1Span8_8_2,cap_adv350B1Span8_8_3,cap_adv350B1Span8_8_4,cap_adv350B1Span8_8_5,cap_adv350B1Span8_8_6,cap_adv350B1Span8_8_7,cap_adv350B1Span8_8_8,cap_adv350B1Span8_8_9,cap_adv350B1Span8_8_10,cap_adv350B1Span8_8_11]
  extra := asRow 0 0

private def leaf_adv350B1Span8_8_0 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4119024221323411561877597755509396400305023428781993569613210629397532371842921333126715848353041420039462014378282186578307591606660142168718483064215039390869451207716223414806007976707504047915204459603351331310341353888989736019249702236979330 (-118603922068986393/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_1 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4103842663181764188242278693249607644123498575219787764573013864651102703362233494211967404502356832235979951390235641030407427177020204713623232884726094878159334648191257639618538819118339610093425263987457193795334973632811280651181803426250882 (-29541695478300897/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_2 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4120051043452212045334202024017922280267929445726848522953748619730695832298865066137867387750828480550857171868128646922014655686965818144040377732738356270839086315586008772940315033722807905433187560899419496387726563895276157649464863074553984 (-47453395391694477/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_3 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3951478038498762910955372912688247497898795551713553672113471367761156980759693154114271626681025629085020676829094031944698307373343982222642297425664152239637503422844655640280693927444831865540916001255717828820838665669987127879568352327352450 (-455118267497077839/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_4 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4039608508037920287195061069240973302173341259835033437737780616770253837928537714053569791532914381160303725027029729479822645860306485486717781023664084159410043714165426347557812247031885207521351325919058052927374548675012050275723572520423554 (-465268845624365439/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_5 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3875337987303424137329594815916138983672747642829013630484613655887770888859673926280561641641664090443660452246392840731813912347914916779411801529307134186670911607020761804599699579014971392263016596007331318899798366165305307705644973182517505 (-17853948544918803/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_6 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3989819694520312597681460603843975452882970150323830307807306712935034421195031239515936763122593519553548823050849384490471124797937629186090038263416952062493930607306145103027045031086579179144975467555622159229516040384518785806875243303366786 (-91906869369382791/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_7 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4086126139537572604348609924211946138955127961785464462281316550502385056302792054676335437117933282962453074673217981556105122190476009492866101916164714700549432778444048165676569736750182050870247055462526712139369543012021017546250543778730113 (-470626601292658137/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_8 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4106776823954614074264071950738325224784229423785959720611768230398521503285406296054560467217575644147005036054901713179328928387243520788128289339234528576614368986361857641248799824359737948621267220860020508859751358107999862402351919011180673 (-94601014140212913/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_9 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3562848966375815472047480685882998453709815702486923122203764458743182012217830908966928708590567797986593238536561717448864978624750515603329444617718225312291165955007089246726153757419192065050652294095217259216966919693214513048227617687797889 (-46774109355628606317/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_10 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 4124637387129327174249987214810279202292481496236210895611167524143133792837472100748155666681725716033485205307997595391432736531889734812769867996583410693398047441438203334236632986190879680126293764416854750880208611935536501874897627633516807 (-95012439221827761/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_11 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2369961500940084665972010758595667880391255677281555528967717191512660282706742203464362389054049986721762690600624121245403311215526596090545960269818033388424972144709826496915878651674918044457184061787736925276491741969025507991463415907451145 (-1188029637502250896839/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_12 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3822508741532943363736944646069315952700524835970011335473269413645741120859037512805274869160511379187899382694453007858625064336810783978575387899469448964408190606910104359431691320809055944803464979549157416828877151725728908794310673511317767 (-14785964008816617/3125000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_13 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3397214966924452254683370424105559856540655790771470097151996689630256590657802314625002318875148735205496914237174586019184581152803646530182586276304072365288049479597381866453775690800179668989770518152142571189808211893194071437715762116583687 (-116548039907910267/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_14 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2163038635181701906412786561225426130496605662057726914706612955806740728866569984359389290378868931185332744601495511859240909003429765431403139531994711906691414797033813526120648184522063865950642934742947109181946434711124998568630049622991111 (-593845646910768942537/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_15 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1914773350625385482507922360878369360015200293870756312218071431195384014253845438487284908320806712254084900779906632834936022710314316351870046130181153539915382697443184680317403471935870961429028029345790272383303194838987208208137981110046985 (-2376121545103006277601/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_16 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1722415538189853846344418826846149208402676541845895725198020568142855315736790381411077208636391927257777377703935022396234888255066992089262694258011868303489129930067012422330260744436652076322309059190956074477582578211726283540760153995272457 (-594065929310252989581/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_17 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3755047814389145438005719373518422996780969690185281928936426312042743593784559191971003899867120664495162244976513625433260664310550763493524602600086023479439427011000319738612404168151113975679172721246433532063041715273312161854424585703436417 (-465970878504032853/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_18 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 3246897344531551780879969097671234140018348587682104590302778380087455936115370412632443845733509611835362977064173893844188244472801307809463374559156800389862812975693051886724970236069800666113904268927057570626536790758296452246204729419464967 (-72782519368440842691/15625000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_19 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1656273419275608116020527440942688996930642075058789956477540772641419248834213791126189106623476806720298560729221801885395369800662253921117033914054592376223713104041579094010360915807779621149065684385012633248838401584900694000471985080074505 (-11383456873260167301/2500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_8_20 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1656273419275608116020527440942688996930642075058789956477540772641419248834213791126189106623476806720298560729221801885395369800662253921117033914054592376223713104041579190918549696252642628622299793210307254238094036549824848725573915562311945 (-11383456927601145351/2500000000000000000:ℚ) true)

private def tree_adv350B1Span8_8 : ChartTree 116 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.split 1 false
                      (.leaf leaf_adv350B1Span8_8_0)
                      (.leaf leaf_adv350B1Span8_8_1))
                    (.leaf leaf_adv350B1Span8_8_2))
                  (.leaf leaf_adv350B1Span8_8_3))
                (.leaf leaf_adv350B1Span8_8_4))
              (.leaf leaf_adv350B1Span8_8_5))
            (.leaf leaf_adv350B1Span8_8_6))
          (.leaf leaf_adv350B1Span8_8_7))
        (.split 1 false
          (.leaf leaf_adv350B1Span8_8_8)
          (.leaf leaf_adv350B1Span8_8_9)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_8_10)
          (.leaf leaf_adv350B1Span8_8_11))
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv350B1Span8_8_12)
              (.leaf leaf_adv350B1Span8_8_13))
            (.leaf leaf_adv350B1Span8_8_14))
          (.split 2 false
            (.leaf leaf_adv350B1Span8_8_15)
            (.leaf leaf_adv350B1Span8_8_16)))))
    (.split 0 false
      (.leaf leaf_adv350B1Span8_8_17)
      (.split 0 true
        (.leaf leaf_adv350B1Span8_8_18)
        (.split 1 false
          (.leaf leaf_adv350B1Span8_8_19)
          (.leaf leaf_adv350B1Span8_8_20))))

private theorem support_adv350B1Span8_8 : ∀ j, ((model_adv350B1Span8_8.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_8_0_valid : leaf_adv350B1Span8_8_0.Valid model_adv350B1Span8_8 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350B1Span8_8_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_1_valid : leaf_adv350B1Span8_8_1.Valid model_adv350B1Span8_8 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_8_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_2_valid : leaf_adv350B1Span8_8_2.Valid model_adv350B1Span8_8 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_8_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_3_valid : leaf_adv350B1Span8_8_3.Valid model_adv350B1Span8_8 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_8_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_4_valid : leaf_adv350B1Span8_8_4.Valid model_adv350B1Span8_8 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B1Span8_8_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_5_valid : leaf_adv350B1Span8_8_5.Valid model_adv350B1Span8_8 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B1Span8_8_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_6_valid : leaf_adv350B1Span8_8_6.Valid model_adv350B1Span8_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_8_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_7_valid : leaf_adv350B1Span8_8_7.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_8_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_8_valid : leaf_adv350B1Span8_8_8.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv350B1Span8_8_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_9_valid : leaf_adv350B1Span8_8_9.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv350B1Span8_8_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_10_valid : leaf_adv350B1Span8_8_10.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_8_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_11_valid : leaf_adv350B1Span8_8_11.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_8_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_12_valid : leaf_adv350B1Span8_8_12.Valid model_adv350B1Span8_8 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_adv350B1Span8_8_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_13_valid : leaf_adv350B1Span8_8_13.Valid model_adv350B1Span8_8 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv350B1Span8_8_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_14_valid : leaf_adv350B1Span8_8_14.Valid model_adv350B1Span8_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_adv350B1Span8_8_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_15_valid : leaf_adv350B1Span8_8_15.Valid model_adv350B1Span8_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_8_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_16_valid : leaf_adv350B1Span8_8_16.Valid model_adv350B1Span8_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_8_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_17_valid : leaf_adv350B1Span8_8_17.Valid model_adv350B1Span8_8 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B1Span8_8_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_18_valid : leaf_adv350B1Span8_8_18.Valid model_adv350B1Span8_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_8_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_19_valid : leaf_adv350B1Span8_8_19.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv350B1Span8_8_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_8_20_valid : leaf_adv350B1Span8_8_20.Valid model_adv350B1Span8_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv350B1Span8_8_20 (by decide +kernel)

private theorem valid_adv350B1Span8_8 : tree_adv350B1Span8_8.Valid model_adv350B1Span8_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_8_0_valid,leaf_adv350B1Span8_8_1_valid⟩,leaf_adv350B1Span8_8_2_valid⟩,leaf_adv350B1Span8_8_3_valid⟩,leaf_adv350B1Span8_8_4_valid⟩,leaf_adv350B1Span8_8_5_valid⟩,leaf_adv350B1Span8_8_6_valid⟩,leaf_adv350B1Span8_8_7_valid⟩,⟨leaf_adv350B1Span8_8_8_valid,leaf_adv350B1Span8_8_9_valid⟩⟩,⟨⟨leaf_adv350B1Span8_8_10_valid,leaf_adv350B1Span8_8_11_valid⟩,⟨⟨⟨leaf_adv350B1Span8_8_12_valid,leaf_adv350B1Span8_8_13_valid⟩,leaf_adv350B1Span8_8_14_valid⟩,⟨leaf_adv350B1Span8_8_15_valid,leaf_adv350B1Span8_8_16_valid⟩⟩⟩⟩,⟨leaf_adv350B1Span8_8_17_valid,⟨leaf_adv350B1Span8_8_18_valid,⟨leaf_adv350B1Span8_8_19_valid,leaf_adv350B1Span8_8_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_8 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_8.orders model_adv350B1Span8_8.signs := by
    simpa only [model_adv350B1Span8_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_8.orders model_adv350B1Span8_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_8.orders model_adv350B1Span8_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_8.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_8_0_valid
    · exact cap_adv350B1Span8_8_1_valid
    · exact cap_adv350B1Span8_8_2_valid
    · exact cap_adv350B1Span8_8_3_valid
    · exact cap_adv350B1Span8_8_4_valid
    · exact cap_adv350B1Span8_8_5_valid
    · exact cap_adv350B1Span8_8_6_valid
    · exact cap_adv350B1Span8_8_7_valid
    · exact cap_adv350B1Span8_8_8_valid
    · exact cap_adv350B1Span8_8_9_valid
    · exact cap_adv350B1Span8_8_10_valid
    · exact cap_adv350B1Span8_8_11_valid
  have hExtra : model_adv350B1Span8_8.extra.eval (chartPoint p X)≤model_adv350B1Span8_8.extra.bound := by
    simp only [model_adv350B1Span8_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_8.signs i (model_adv350B1Span8_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_8 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_8 valid_adv350B1Span8_8
private def cap_adv350B1Span8_9_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_9_8_valid : cap_adv350B1Span8_9_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_9_8) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_9 : ChartReplay 64 58 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 16743262447839706407775666613942847120786824449658301703680221237442098957548635785696168932329824151203009334951877772007311177412951290679380710602515720179558685849513637708295081971249123879203636039945225684346443973757882751909842206409178894977533468716645605738766777981082366600810452754702194960322632570299855146304705449951457234914954534905237041072011984806433494258122866560390008037555412725442885111165007434508537964978227125067282124933310925156924890235740008646983300404351314684753936175851008437034243760594246669027915254749520195652672457738459716681008317916652342650077913195558921551316518163458218003071411913547250557617075801920388955777339792927435615288501390420200120197248964896556207139602967275730465042957005415549621588295360458828788080157750095437674285777915357610585308815622318311280581846284661332827884717160762075647787855427603495945541789007183959856052910294586681332011732765675998179834381321737474694086793376266911598150358176422280761762656750596923171434730044384312318779296678935481352053723059198604768478583927447431624274411063022284353154006707019796695156275039085996868614128390350734697334232356174071862888212898382538078633263316069314017286950257136539120933611900747456447651478513882635781310805202181971613032684432790997674533384568590978480994006631793222344651499106398142655400506916544703193753244038285590938495545563420995700090722903642801094488631663635080282664592890298436036522052233974055779044965486982193654176216984 j.val
  caps := ![cap_adv350B1Span8_8_0,cap_adv350B1Span8_8_3,cap_adv350B1Span8_8_2,cap_adv350B1Span8_8_4,cap_adv350B1Span8_8_1,cap_adv350B1Span8_8_7,cap_adv350B1Span8_8_11,cap_adv350B1Span8_8_10,cap_adv350B1Span8_9_8,cap_adv350B1Span8_8_6,cap_adv350B1Span8_8_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_9_0 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4126363022380080640413491302533560119499878652281809317331060712022608491019507196776126222418202199099858833025223004698090741204504705214574323366858505868566978706459453295370628137476298300188698674600352156840841911251092119208164606246011010 (-1485190464695313/312500000000000:ℚ) true)
private def leaf_adv350B1Span8_9_1 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4117383707444403995927603774619667787266607171307059802360913931845935112841048113170517357625216501465494738982475086275667830458348035543965382318228187350358460217982062814812232618275461818723544713674672963429105009639061144990041500251353216 (-474226741699218873/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_2 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3964555291101277907253952918981787769642393666670168127592811200323097743050258069886348471413770735705460080327969494550574316062207877044670472133271063682676381743218217223641486964009084817695838330669393666282853871612903825929806595306786946 (-456624468387831033/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_3 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3964409298050901860623102807583924369642187660042058712284627899607189658711891289405112057007831771976889166908716526350134625056683398039569809640288272928358813243277678571268919709612280243653002172939083915430433753462703534137634009258229890 (-222952952766183/48828125000000:ℚ) true)
private def leaf_adv350B1Span8_9_4 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4058008425020687720497527426765959257970288802500178002472064115167549876493410784798412385143922319225537684516442511470660323324332562544350249394933693841279802867914923736728829156242974071643724722878410052070179712704399235189410135820828932 (-58423510946977851/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_5 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 4052292582211278396298062397179147897979104513549698026797179028142874895521836443933371276019425834115741664723289374056884935831683396654862828213593867406396299379285704888875629040815367187903842976907389465591263667044769823400694197467156610 (-23336487736576191/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_6 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3822564690341543918597195710444732881982876785850755291602777479121375665762508414044575792496634495082282806997285016676545216559037656076238414717891324724737501957154113280470851057801683878171809960415665503219426269124296164371095294685839621 (-23559185432741577/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_7 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3698085181078219373921761177338275109111672571251391267189211180907960592355809825602021716704042998482662299936216335783448534546875393741874741073859221902534263918861203176237306749082712751840455459463074407473480953517609674829766880835321986 (-237637355381769609/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_8 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3959275031125310435169181274942764039959318390813503888353282439474984515954466638762945560769221403358943908520166641803809762666065795798971872913064342183276459549096810402389934581183270064514619548230612499818982367463059458089482920552407169 (-92665165664926869/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_9 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 3488680433463441798308343255752887619909577977754938655656834332670138790225552717352194182330251927916967178894680854369657977710296581477188419958798931862535512719256971341378465120054014263889008673966698089698084414024837065254581427241058565 (-464148045538938219/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_9_10 : ReplayLeaf 58 11 := (decodeReplayLeaf 16 2832140126698129620613936238890254526502937398274267947274491875098367233337803765533189290223687654204836794978198689077949552002174291465403164565273081566354636433451459221294895071866609218323839818852233546397967971377909974638877197247545610 (-14339051330692239/3125000000000000:ℚ) true)

private def tree_adv350B1Span8_9 : ChartTree 58 11 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv350B1Span8_9_0)
                (.leaf leaf_adv350B1Span8_9_1))
              (.leaf leaf_adv350B1Span8_9_2))
            (.leaf leaf_adv350B1Span8_9_3))
          (.leaf leaf_adv350B1Span8_9_4))
        (.split 1 false
          (.leaf leaf_adv350B1Span8_9_5)
          (.leaf leaf_adv350B1Span8_9_6)))
      (.leaf leaf_adv350B1Span8_9_7))
    (.split 0 false
      (.leaf leaf_adv350B1Span8_9_8)
      (.split 0 true
        (.leaf leaf_adv350B1Span8_9_9)
        (.leaf leaf_adv350B1Span8_9_10)))

private theorem support_adv350B1Span8_9 : ∀ j, ((model_adv350B1Span8_9.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_9_0_valid : leaf_adv350B1Span8_9_0.Valid model_adv350B1Span8_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B1Span8_9_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_1_valid : leaf_adv350B1Span8_9_1.Valid model_adv350B1Span8_9 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_9_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_2_valid : leaf_adv350B1Span8_9_2.Valid model_adv350B1Span8_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_9_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_3_valid : leaf_adv350B1Span8_9_3.Valid model_adv350B1Span8_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_9_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_4_valid : leaf_adv350B1Span8_9_4.Valid model_adv350B1Span8_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_9_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_5_valid : leaf_adv350B1Span8_9_5.Valid model_adv350B1Span8_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B1Span8_9_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_6_valid : leaf_adv350B1Span8_9_6.Valid model_adv350B1Span8_9 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B1Span8_9_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_7_valid : leaf_adv350B1Span8_9_7.Valid model_adv350B1Span8_9 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_9_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_8_valid : leaf_adv350B1Span8_9_8.Valid model_adv350B1Span8_9 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B1Span8_9_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_9_valid : leaf_adv350B1Span8_9_9.Valid model_adv350B1Span8_9 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_9_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_9_10_valid : leaf_adv350B1Span8_9_10.Valid model_adv350B1Span8_9 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B1Span8_9_10 (by decide +kernel)

private theorem valid_adv350B1Span8_9 : tree_adv350B1Span8_9.Valid model_adv350B1Span8_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_9_0_valid,leaf_adv350B1Span8_9_1_valid⟩,leaf_adv350B1Span8_9_2_valid⟩,leaf_adv350B1Span8_9_3_valid⟩,leaf_adv350B1Span8_9_4_valid⟩,⟨leaf_adv350B1Span8_9_5_valid,leaf_adv350B1Span8_9_6_valid⟩⟩,leaf_adv350B1Span8_9_7_valid⟩,⟨leaf_adv350B1Span8_9_8_valid,⟨leaf_adv350B1Span8_9_9_valid,leaf_adv350B1Span8_9_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_9 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_9.orders model_adv350B1Span8_9.signs := by
    simpa only [model_adv350B1Span8_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_9.orders model_adv350B1Span8_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_9.orders model_adv350B1Span8_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_9.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_8_0_valid
    · exact cap_adv350B1Span8_8_3_valid
    · exact cap_adv350B1Span8_8_2_valid
    · exact cap_adv350B1Span8_8_4_valid
    · exact cap_adv350B1Span8_8_1_valid
    · exact cap_adv350B1Span8_8_7_valid
    · exact cap_adv350B1Span8_8_11_valid
    · exact cap_adv350B1Span8_8_10_valid
    · exact cap_adv350B1Span8_9_8_valid
    · exact cap_adv350B1Span8_8_6_valid
    · exact cap_adv350B1Span8_8_9_valid
  have hExtra : model_adv350B1Span8_9.extra.eval (chartPoint p X)≤model_adv350B1Span8_9.extra.bound := by
    simp only [model_adv350B1Span8_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_9.signs i (model_adv350B1Span8_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_9 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_9 valid_adv350B1Span8_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_8 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_9 p ha hb X h

#print axioms solution
