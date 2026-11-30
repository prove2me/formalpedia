-- Prove2me | solution 1 for Hlawka320.advB1Span8p2Region1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:58:01.044143+00:00
-- url     : https://prove2.me/submissions/9ea1a4de-e894-4826-875a-e6e6bc73a436

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225320702592, 10225320702595), (10452161957323, 10452161957326), (10680510753026, 10680510753029),
  (10910354383062, 10910354383065), (11141680433807, 11141680433810), (11374476773726, 11374476773729), (11608731543014, 11608731543017),
  (11844433143758, 11844433143761), (12081570230582, 12081570230585), (12320131701754, 12320131701757), (12560106690722, 12560106690725),
  (12801484558055, 12801484558058), (13044254883758, 13044254883761), (13288407459948, 13288407459951), (13533932283864, 13533932283867),
  (13780819551194, 13780819551197), (14029059649698, 14029059649701), (14278643153115, 14278643153118), (14529560815335, 14529560815338),
  (14781803564819, 14781803564822), (15035362499259, 15035362499262), (15290228880461, 15290228880464), (15546394129446, 15546394129449),
  (15803849821742, 15803849821745), (16062587682873, 16062587682876), (16322599584034, 16322599584037), (16583877537926, 16583877537929),
  (16846413694764, 16846413694767), (17110200338438, 17110200338441), (17375229882816, 17375229882819), (17641494868198, 17641494868201),
  (17908987957891, 17908987957894), (18177701934919, 18177701934922), (18447629698855, 18447629698858), (18718764262764, 18718764262767),
  (18991098750260, 18991098750263), (19264626392662, 19264626392665), (19539340526261, 19539340526264), (19815234589673, 19815234589676),
  (20092302121286, 20092302121289), (20370536756800, 20370536756803), (20649932226844, 20649932226847), (20930482354677, 20930482354680),
  (21212181053964, 21212181053967), (21495022326626, 21495022326629), (21779000260762, 21779000260765), (22064109028636, 22064109028639),
  (22350342884729, 22350342884732), (22637696163856, 22637696163859), (22926163279337, 22926163279340), (23215738721234, 23215738721237),
  (23506417054631, 23506417054634), (23798192917979, 23798192917982), (24091061021483, 24091061021486), (24385016145539, 24385016145542),
  (24680053139223, 24680053139226), (24976166918820, 24976166918823), (25273352466397, 25273352466400), (25571604828420, 25571604828423),
  (25870919114407, 25870919114410), (26171290495627, 26171290495630), (26472714203828, 26472714203831), (26775185530006, 26775185530009),
  (27078699823207, 27078699823210)
]

def supportGridAdverse375BLower320B1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span8N64 : supportGridAdverse375BLower320B1Span8N64.Valid (263/183:ℚ) (263/183:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_Hlawka320_advB1Span8p2Region1Part0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_0_valid : cap_Hlawka320_advB1Span8p2Region1Part0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_1_valid : cap_Hlawka320_advB1Span8p2Region1Part0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_2_valid : cap_Hlawka320_advB1Span8p2Region1Part0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3336748673337/5000000000000:ℚ),(39167527/100000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_3_valid : cap_Hlawka320_advB1Span8p2Region1Part0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(14235457/50000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_4_valid : cap_Hlawka320_advB1Span8p2Region1Part0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(49864141/100000000:ℚ),(1396433/4000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_5_valid : cap_Hlawka320_advB1Span8p2Region1Part0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_5) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(39167527/100000000:ℚ),(14235457/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_6_valid : cap_Hlawka320_advB1Span8p2Region1Part0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(1396433/4000000:ℚ),(49864141/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_7_valid : cap_Hlawka320_advB1Span8p2Region1Part0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_7) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7743158629283/10000000000000:ℚ),(14235457/50000000:ℚ),(14235457/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_8_valid : cap_Hlawka320_advB1Span8p2Region1Part0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3158849382247/5000000000000:ℚ),(24890271/100000000:ℚ),(49864141/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_9_valid : cap_Hlawka320_advB1Span8p2Region1Part0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part0_10_valid : cap_Hlawka320_advB1Span8p2Region1Part0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka320_advB1Span8p2Region1Part0 : ChartReplay 64 101 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span8N64 (by decide) (263/183:ℚ) 24476303770809881309823863692179795036688636364329506307157190612909111933574753850407608354602793812025898052201891063721498399614922573630189790639626561488619896847458461780434779459149729453719579888843927753089787107409203130805462812227070516778979916318696046802864771685392518514790819413415029724423027634738258737758536578618373901813778900092033976062448148212491729224438253974191507127634177398779578802177636477430065102238817264026699680745001775757086753565334854657656150224811536461626323915299291279504316464773920328845058065840667844973969550657386201390718454440783661232949610638484854494702873655837812497395502116575458495449826205717687995336634733919277374821972490640132919060208388587984812929634635822028364292755722003941767087394513599988298108585562286324553031482144044221178846539000918314526489292637176961613684042652802709606801309909009075185151220845906112575910039668424927644837052774500038371130571146875760479401939684347582837842040256864197374700444764921403245391275487060685852837507519969118743704258916273878620764498684534202962426145736807795474951828197362758734141268796052325512110422697770308474519734257248367046037336795276999182001202810450050654090919536829937354216022238703036209141195505017476435126968006088369981440535093581552658569722552820905407316376543793478329653618466912506927887317156361552660882179771641483071557733918854397775528268272072518105552552825372787894410592298732834413272170725969015463075300464548540837360017083313692826893481456824901694749030938287959993528970839497992050863216330774971543008257760078468802925472096649070267752644955128472496382156171029520514715949905453654398651639434510419504745705968461033972942930316533418403814017926517225934059660703331067282401034776004437750137225688670232753636561679416540182436839865809219090858163925243050968708463583031507827945812107496472605754738415951035786180076446800186605454250873114968703637944647594579413949741281087637642586761112737052654106395108032851721210576250861487917281280184206346654528475054399416201205768014805054378675671438452981866091026959349057064065549787734220777129728167361398176063450444355135731297110906165311813296802157587070276022868380979863142220067328553506621298919729225823915090804151905436617749063781189416281072659855038662592936795237983653279714113929878835488413239989360253439096840447731166503277863999298774687394721756912895303245849577935473294741041075027505764906044300555820769235300819394120025945862079025974633821534776505917154314727246311148462796804655074346331851601050922629546625399181201933473832890 j.val
  caps := ![cap_Hlawka320_advB1Span8p2Region1Part0_0,cap_Hlawka320_advB1Span8p2Region1Part0_1,cap_Hlawka320_advB1Span8p2Region1Part0_2,cap_Hlawka320_advB1Span8p2Region1Part0_3,cap_Hlawka320_advB1Span8p2Region1Part0_4,cap_Hlawka320_advB1Span8p2Region1Part0_5,cap_Hlawka320_advB1Span8p2Region1Part0_6,cap_Hlawka320_advB1Span8p2Region1Part0_7,cap_Hlawka320_advB1Span8p2Region1Part0_8,cap_Hlawka320_advB1Span8p2Region1Part0_9,cap_Hlawka320_advB1Span8p2Region1Part0_10]
  extra := asRow 0 0

private def leaf_Hlawka320_advB1Span8p2Region1Part0_0 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 3504266943247229975380921077161426642130427239099034418153261027886229548567866449274166898576551188880054527405479146142951351969617079237957423967548399211793409337895596876080302029762679749532317115570377261750561095110410267200783598829654146 (-171836945063701607376387/42575000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_1 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 3512759180566129780633294301339094521252415354706694414553919309949702460724399339247465348718741521914091219147882668636748566485694345105454867997289270100757784858768309044750369224650049722776311218599773929868015951328499470714702980644708481 (-3445067523930096849848667/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_2 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 3515065167494925839901887496128757344960116060850318920504049626747008714282119870245295970297798439122616818346228065463949575342782785133515758213132862095214114268753349890541487576179623181551569088477163870582499619678267805447332880188457089 (-3447329090672664809220927/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_3 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2303775727368849255460298414166440912628772091345538452200719345801907466451568379238519464976903499397698880999323663654025025173900076838811873958156862616395979572641042042742561580333316378406645545292105625765942758209767077883941812564349057 (-174479065228232092716387/42575000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_4 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 3532488897583491564361871034536929563868683236975424132013089140732875882052752687524144045415825235340524537057927833420914208933579525801776727395494505438014941288907599964700355072491167055011728694968070119462903159823757167589840275477184771 (-1732208515276466819479527/425750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_5 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2502676424778918434853770832626246298418060881051422851138471386954566675997182033855077781005061909937734008729693399444178692380241094247990308537013944033604660830659075830287932532602176794190696336034967161360859004990196421844031228507615492 (-1745992977350738963538771/425750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_6 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1774825350224348518384858625512837937661081713978182142511629718761696209445566507214576548523083883329356814748100377023283802096699406310520565196320412480089904321244053195365550280264118775203011634072398669942596272663981599590871706909638917 (-871969910466822443485581/212875000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_7 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2772638334328708188110645742424444868544237465850370967566246136284426959961051762298654014433969028399412252046747779874705485691991065977333711644138296161171384765168993072010274428350042688127773347679408598454777020342453737852628120926036230 (-878195709355828089392979/212875000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_8 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1501268651581158036381666473808624136077842887900376603480602049085279930140643455646936377798132920246533339950604405414922146162063617508433151254245843927571522463519150282702433517307698965701081403773829781183384941271481177917949442638872839 (-3472842443958206326066581/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_9 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1719650552236307318070811018682381462319035202021858641021562198413458340429834928639351743373328380781880476161866305506816516883136025382577064322574505510309397993436301844273727312466270269072164288381320520168261885373841959065850559687520520 (-3502436611507861425749001/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_10 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 456338018865912055841333980056118826698007422078357042267270071629904895496761689284030330519872683348008352628848310220981446081645514725841245549807986052471025861325783751996105051583234250405291274613960769149605073056101910377447535195226242 (-343783335633791238354369/85150000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_11 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 929149627138987197785001341858107707561382156257373149262559121099746988057881112884854456026257938369411572903235802061592413987021905450939073102153645045212599517885605582420909449543449659019057503178564316817717374582250855649125470662553861 (-703538484560157092373381/170300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_12 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2763344685025155964689448166460109438814369398708878757358835215124539426671708552534491561530590021410948941857960790830072823607608555877567020433600669169884178237033599330144831046513055834288724541878698512737187229534270357405552386530816130 (-1726768361433950721588339/425750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_13 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2399257422350942149778801455264154958269636514182489894971399191463464677950617805181537349130601588444044851653798481315810732256130124134113048819492061755948124547488236593216007529143716434089315105448868977751557581701382213252148410370769155 (-175111096502965827219123/42575000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_14 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1774120546308179072018895014161096185631703689850714134937539013250590897884493143942952730112014031753382291283902773714017782751798308452268707732128004045423302481632628881798485050071140246715613395400266146276954910927504345251154301198852226 (-87085242583444220691387/21287500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_15 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1162831755755144566846447203573930075578322116121800787458311512515376677324871820611975512535994644664476404961101765502813242197405845010148295145547946324682921612887511872488876902550077219775421946460480555861795812817000040799584583070699779 (-3511128913511841116036553/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_16 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2775907380498290182601940374292103765839514058888920518516740116690447512505336481706905224217834741992602458186599571105365354827920434166827204154373754790663950371770332926055981833067983584385005874802936975898575643087317154482404171149537410 (-3452625318942348430620927/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_17 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 2057939345210503534510990788627575920903763128300865812255910159096920384759026534258574654711961796687720228167456016640802029600050202396232700232027906250492490484385674001201907858504983640318402309950745753517243925078207633131569303779881219 (-3499555529125299961372473/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_18 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1569888015998012466512066674094101115428456582617541186598450096462134785222336221551286938848357964249496013320112283593385949909926272909003844663082328157391652048503733715597687174865323923447277060783613848497097866809248918533484635612876930 (-87190369475149908448899/21287500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_19 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1133520466654773281000027249968659016601591028355224004931665955977735477830051061455691759733955579287918520572395407861467450668151357291692450591365731449924861006974257603231400214292370342790371453796216461194832009091060494071963013799805187 (-3513578381306244670185093/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part0_20 : ReplayLeaf 101 11 := (decodeReplayLeaf 16 1358459109251954362459638033899600083248030540335662149548888928792917854116228073120922580987657362011205159844672602153116826482281483549364659403293016297282420629410271639336534110993159344333151986413729039415144780532879142442861025884364930 (-3506018501161302997500303/851500000000000000000000:ℚ) true)

private def tree_Hlawka320_advB1Span8p2Region1Part0 : ChartTree 101 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_0)
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_1))
          (.split 2 false
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_2)
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_3)))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_4)
            (.split 0 false
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_5)
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_6)))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_7)
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_8))
            (.split 0 false
              (.split 0 true
                (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_9)
                (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_10))
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_11)))))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_12)
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_13))
        (.split 0 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_14)
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_15))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_16)
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_17))
        (.split 0 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_18)
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_19)))
      (.leaf leaf_Hlawka320_advB1Span8p2Region1Part0_20))

private theorem support_Hlawka320_advB1Span8p2Region1Part0 : ∀ j, ((model_Hlawka320_advB1Span8p2Region1Part0.support j).witness).Valid supportGridAdverse375BLower320B1Span8N64 (263/183:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_0_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_0.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_0 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_1_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_1.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_1 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_2_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_2.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_2 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_3_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_3.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_3 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_4_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_4.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_4 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_5_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_5.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_5 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_6_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_6.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_6 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_7_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_7.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_Hlawka320_advB1Span8p2Region1Part0_7 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_8_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_8.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_Hlawka320_advB1Span8p2Region1Part0_8 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_9_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_9.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 0 true false) leaf_Hlawka320_advB1Span8p2Region1Part0_9 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_10_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_10.Valid model_Hlawka320_advB1Span8p2Region1Part0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 0 true true) leaf_Hlawka320_advB1Span8p2Region1Part0_10 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_11_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_11.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_11 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_12_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_12.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_12 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_13_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_13.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_13 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_14_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_14.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_14 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_15_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_15.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_15 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_16_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_16.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_16 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_17_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_17.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_17 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_18_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_18.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part0_18 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_19_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_19.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part0_19 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part0_20_valid : leaf_Hlawka320_advB1Span8p2Region1Part0_20.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_Hlawka320_advB1Span8p2Region1Part0_20 (by decide +kernel)

private theorem valid_Hlawka320_advB1Span8p2Region1Part0 : tree_Hlawka320_advB1Span8p2Region1Part0.Valid model_Hlawka320_advB1Span8p2Region1Part0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_0_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_1_valid⟩,⟨leaf_Hlawka320_advB1Span8p2Region1Part0_2_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_3_valid⟩⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_4_valid,⟨leaf_Hlawka320_advB1Span8p2Region1Part0_5_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_6_valid⟩⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_7_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_8_valid⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_9_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_10_valid⟩,leaf_Hlawka320_advB1Span8p2Region1Part0_11_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_12_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_13_valid⟩,⟨leaf_Hlawka320_advB1Span8p2Region1Part0_14_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_15_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part0_16_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_17_valid⟩,⟨leaf_Hlawka320_advB1Span8p2Region1Part0_18_valid,leaf_Hlawka320_advB1Span8p2Region1Part0_19_valid⟩⟩,leaf_Hlawka320_advB1Span8p2Region1Part0_20_valid⟩⟩

theorem middlePrimal_replay_Hlawka320_advB1Span8p2Region1Part0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])  (hRegion : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]]) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka320_advB1Span8p2Region1Part0.orders model_Hlawka320_advB1Span8p2Region1Part0.signs := by
    simpa only [model_Hlawka320_advB1Span8p2Region1Part0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka320_advB1Span8p2Region1Part0.orders model_Hlawka320_advB1Span8p2Region1Part0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka320_advB1Span8p2Region1Part0.orders model_Hlawka320_advB1Span8p2Region1Part0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka320_advB1Span8p2Region1Part0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_0_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_1_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_2_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_3_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_4_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_5_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_6_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_7_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_8_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_9_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part0_10_valid
  have hExtra : model_Hlawka320_advB1Span8p2Region1Part0.extra.eval (chartPoint p X)≤model_Hlawka320_advB1Span8p2Region1Part0.extra.bound := by
    simp only [model_Hlawka320_advB1Span8p2Region1Part0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka320_advB1Span8p2Region1Part0.signs i (model_Hlawka320_advB1Span8p2Region1Part0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka320_advB1Span8p2Region1Part0 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridAdverse375BLower320B1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span8N64,support_Hlawka320_advB1Span8p2Region1Part0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_Hlawka320_advB1Span8p2Region1Part0] using hRegion) tree_Hlawka320_advB1Span8p2Region1Part0 valid_Hlawka320_advB1Span8p2Region1Part0

private def cap_Hlawka320_advB1Span8p2Region1Part1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_0_valid : cap_Hlawka320_advB1Span8p2Region1Part1_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_1_valid : cap_Hlawka320_advB1Span8p2Region1Part1_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_2_valid : cap_Hlawka320_advB1Span8p2Region1Part1_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_3_valid : cap_Hlawka320_advB1Span8p2Region1Part1_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_3) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(14235457/50000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_4_valid : cap_Hlawka320_advB1Span8p2Region1Part1_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_4) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(49864141/100000000:ℚ),(1396433/4000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_5_valid : cap_Hlawka320_advB1Span8p2Region1Part1_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_5) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(439983118601/500000000000:ℚ),(30101523/100000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_6_valid : cap_Hlawka320_advB1Span8p2Region1Part1_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_6) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7157721404283/10000000000000:ℚ),(51994069/100000000:ℚ),(2447463/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_7_valid : cap_Hlawka320_advB1Span8p2Region1Part1_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_7) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_8_valid : cap_Hlawka320_advB1Span8p2Region1Part1_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3336748673337/5000000000000:ℚ),(39167527/100000000:ℚ),(39167527/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_9_valid : cap_Hlawka320_advB1Span8p2Region1Part1_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_9) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_10 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8799662349301/10000000000000:ℚ),(30101523/100000000:ℚ),(15167/1250000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_10_valid : cap_Hlawka320_advB1Span8p2Region1Part1_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_10) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3604163998337/5000000000000:ℚ),(39167527/100000000:ℚ),(14235457/50000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_11_valid : cap_Hlawka320_advB1Span8p2Region1Part1_11.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_11) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_12 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7157721402609/10000000000000:ℚ),(51994069/100000000:ℚ),(1034303/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_12_valid : cap_Hlawka320_advB1Span8p2Region1Part1_12.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_12) (p:=(131/40:ℚ)) (caps:=![⟨(974463656339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(974463656339/2500000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(401887118601/500000000000:ℚ),(10210763/25000000:ℚ),(10207101/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_13_valid : cap_Hlawka320_advB1Span8p2Region1Part1_13.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_13) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span8p2Region1Part1_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5816671054283/10000000000000:ℚ),(1396433/4000000:ℚ),(49864141/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span8p2Region1Part1_14_valid : cap_Hlawka320_advB1Span8p2Region1Part1_14.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span8p2Region1Part1_14) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(974463656339/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka320_advB1Span8p2Region1Part1 : ChartReplay 64 98 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span8N64 (by decide) (263/183:ℚ) 38252188052477626425272322093391699000410598810160675438078508593832660344426271121811576772412568544166996328226568594355248233982367740098655182900573351658055749035402207478091976848742718987706927882687359290212111143368584657423967351242184199322782021174942972004934713257336618237070117206347995792151365174812359673226953865892022477257727012881958744053434218664863317621351830073635599902859943234584529302236588047949467063541313692055485482740973976850954294185007895541176350458478033633471799124319946901852207557765913152202549666494689958547158843573280474601603895786477977900143433517694993662230075674368829230435120664010674245326455705209014838786636290543289014614238962623418005594335667126252940897242252192814298200510515035766372991350260563888904410096233605562173545202610403402474900193347137441150900000195906115480706248274986038922502568595788208566118639111602540992503549018463290644531910153584999691787755422633420466046724884141405997967308024900825299437475202839540368642422983365356064596077385986697674288597678976626394701882502985407016832902282856733336055610410362528227518386054690408258651933735514183840790833043972083081569148695260197812156712752028192122551150447059893992776448295461855050186392884622886855208202823846996188582549512517823671548142434369926365529899737654813378647241340339683712554037008634142012614031997562651331545301682949793907023515343836042674700489738474790750779574415241492695788331035945832868027225310795007269390124790725915770641813030334751610879981969487292739640800458558499105048525544154948066682010048842455636695003390042809050733192913859455400060267683453989324914021917393871905645216525298805386872310586924592177602545822671419778594521090258310748509024424405160643001504376294795174722111365290465316678533361421942764286964697470134335664252927778549599595362933166399540617842831887725420271629103999351422514084327402637352880029339610768308401460732744895305016393176195416868336576582384640362131080101453971145811008645942506780456436124494762225091284784203208533214888071780620049830105789670661983712923588175920354835362859030166465961297893771677838257464646946304607963657851821808060534565566924623655455171465963872576192223747895082420016368000882062333611578424955882291749846718541384786665921543343351654641415182973058859334548319161168021065934714304806193543872471340858757901516724432134668433610336537896695551424393304008487066047125079660710631712077342380848925159588313509030159297328064455339409308881218945937 j.val
  caps := ![cap_Hlawka320_advB1Span8p2Region1Part1_0,cap_Hlawka320_advB1Span8p2Region1Part1_1,cap_Hlawka320_advB1Span8p2Region1Part1_2,cap_Hlawka320_advB1Span8p2Region1Part1_3,cap_Hlawka320_advB1Span8p2Region1Part1_4,cap_Hlawka320_advB1Span8p2Region1Part1_5,cap_Hlawka320_advB1Span8p2Region1Part1_6,cap_Hlawka320_advB1Span8p2Region1Part1_7,cap_Hlawka320_advB1Span8p2Region1Part1_8,cap_Hlawka320_advB1Span8p2Region1Part1_9,cap_Hlawka320_advB1Span8p2Region1Part1_10,cap_Hlawka320_advB1Span8p2Region1Part1_11,cap_Hlawka320_advB1Span8p2Region1Part1_12,cap_Hlawka320_advB1Span8p2Region1Part1_13,cap_Hlawka320_advB1Span8p2Region1Part1_14]
  extra := asRow 0 0

private def leaf_Hlawka320_advB1Span8p2Region1Part1_0 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 3592766367569363009551436766818914079695703396945425264238928046554177853381022233507099977048326282800281953759807213757011518910916296275039436497568976569574303781283139985846318117701184144620567574286020125955208020369620435962496242623934720 (-3523532907735706117711257/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_1 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 3521794288028819568161533203292681493163192920241630004281192756641099843515159782706105816699876963289489920010803878334886109779437130615442958779417723029076600276495745795459114829156729787293722773841978150430958568704355764500084822790557952 (-3453928511506230398295111/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_2 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 2889476793943648521474063822638647152861932452470651599961078244534563992113454999080911031596094831537664894784300166990246805393946155881189804377207056046854466029465288431867361044007719907346769800215477723811441559203491513777977606690566400 (-3507509481852110911208667/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_3 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 3002088071018251514777460385540804435932732187844088686593797475303996575044367424336962164344142964474146291487073073646662013349679162407122730036515341964607666296501231799142659836125031797349434223994045914206559810561856065602410876030234880 (-3493836712789439863819953/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_4 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 2095677311503494362605912107021200925632213227499890269669281848492641402190130749190537965708666832883373107440606292679498968716496578407969882575395600179161310679193321204105902808630159919867853239400758657183683897640496964696054460515725568 (-3507989309047424042543121/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_5 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 2045102688113130487221250569720731706627987648534226702164101004031922774156000351968760365665520163564607205754789298572224286128136732255586605567706102891936475326882810740874719069220347584350943232154190142391099782049181641278119746936205571 (-43922984323368444293067/10643750000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_6 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 2980592111584117893607641969249836665213748072692934923930621970994674993190800060724002235206130274871722253200532200948867515786368663249115177785999712557308919064483762673205378064923266677631642691372944415316327462999062793323006676908949634 (-3506942044834180325364747/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_7 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1746572712602922584961256726966017580125422027023537507275784240960392336191711074091385983464876844355079332752141934254246705846735556072417056570096888094634507273041045450195033426108585471589520276890157974767757906369970554708553211881029762 (-699141828921043484865657/170300000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_8 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1127655531210153316955177651285427936708532490634687403782748567005775286303266842778992305298241446428918940610342071118425061405748152696895648051214694928633913918787254367519614453222907899990100522510452724538951790241104860525457695361704066 (-435627627965623260045183/106437500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_9 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1351993166912708338539987829813715982575469491699614550016519221229490796848397402321601195362886156863321205115906174334716295176247849716199631875729880046439881532518734635216640890716156696838887706541045776959078364963365389995414903834202242 (-21890910571454161119213/5321875000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_10 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1311039863222637048382174868849832163037346147379723465470764398253202415028480452052748058613182019081626671550903712271021140013663322701797211895818631438568282722128544585486252018164809352208586121056445148581993318911532328984868040839442562 (-3492327625039205203128447/851500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_11 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 3052691319986200650663825962028206549376074354826293358665753944654392161475585944110135815659813008285192286911906631801436670292669484572331903534074230288552127230026799216663650112526636937031911199454678422411210157589402861561589620958482688 (-139472645165071585425381/34060000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_12 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 2578709240757772227623993341351391736538519028768110686093306108954780404247901938625731547283454886226637948351100979793885612659216394969492641627296603730762820947987199287255985192037854242255719221859858144198273291496592875042835402322350339 (-86073887557593272883249/21287500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_13 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 3334944411796435203294536441963209724650832071554713998720513420503840179848342971234743153558461692197393913762130061729184966287393482102169765962389663770342169835498283131971451675942427712542872406137115229790318986367368604268824150790971648 (-431076589327942534530837/106437500000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_14 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1708812814793710225299678848237880911776001577952853213903527941682842381764058918460785503511800665705886549566596251898475698375630423565415332723827069679763622301049757666246641550201258800217975077184028781852832888061395578068053292063125760 (-140897494958425242597129/34060000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span8p2Region1Part1_15 : ReplayLeaf 98 15 := (decodeReplayLeaf 16 1311092139413913383150785885644441852984949163196576044412799603671274098696941371871761653615993438082098500266201306378572937657155010050549008651560693016902322876418721042645410216371197070808026030480489912590676399851479412608414434086342786 (-43831349579564498360241/10643750000000000000000:ℚ) true)

private def tree_Hlawka320_advB1Span8p2Region1Part1 : ChartTree 98 15 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_0)
        (.split 1 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_1)
          (.split 1 false
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_2)
            (.split 2 false
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_3)
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_4)))))
      (.split 1 false
        (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_5)
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_6)
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_7)
                (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_8))
              (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_9))
            (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_10)))))
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_11)
        (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_12))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_13)
          (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_14))
        (.leaf leaf_Hlawka320_advB1Span8p2Region1Part1_15)))

private theorem support_Hlawka320_advB1Span8p2Region1Part1 : ∀ j, ((model_Hlawka320_advB1Span8p2Region1Part1.support j).witness).Valid supportGridAdverse375BLower320B1Span8N64 (263/183:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_0_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_0.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_0 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_1_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_1.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_1 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_2_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_2.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_2 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_3_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_3.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false true).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_3 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_4_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_4.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 false true).bisect 2 false true) leaf_Hlawka320_advB1Span8p2Region1Part1_4 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_5_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_5.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_5 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_6_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_6.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_6 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_7_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_7.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_7 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_8_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_8.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part1_8 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_9_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_9.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka320_advB1Span8p2Region1Part1_9 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_10_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_10.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_Hlawka320_advB1Span8p2Region1Part1_10 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_11_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_11.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_11 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_12_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_12.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part1_12 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_13_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_13.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_Hlawka320_advB1Span8p2Region1Part1_13 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_14_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_14.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_Hlawka320_advB1Span8p2Region1Part1_14 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span8p2Region1Part1_15_valid : leaf_Hlawka320_advB1Span8p2Region1Part1_15.Valid model_Hlawka320_advB1Span8p2Region1Part1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span8p2Region1Part1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka320_advB1Span8p2Region1Part1_15 (by decide +kernel)

private theorem valid_Hlawka320_advB1Span8p2Region1Part1 : tree_Hlawka320_advB1Span8p2Region1Part1.Valid model_Hlawka320_advB1Span8p2Region1Part1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) := by
  exact ⟨⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part1_0_valid,⟨leaf_Hlawka320_advB1Span8p2Region1Part1_1_valid,⟨leaf_Hlawka320_advB1Span8p2Region1Part1_2_valid,⟨leaf_Hlawka320_advB1Span8p2Region1Part1_3_valid,leaf_Hlawka320_advB1Span8p2Region1Part1_4_valid⟩⟩⟩⟩,⟨leaf_Hlawka320_advB1Span8p2Region1Part1_5_valid,⟨leaf_Hlawka320_advB1Span8p2Region1Part1_6_valid,⟨⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part1_7_valid,leaf_Hlawka320_advB1Span8p2Region1Part1_8_valid⟩,leaf_Hlawka320_advB1Span8p2Region1Part1_9_valid⟩,leaf_Hlawka320_advB1Span8p2Region1Part1_10_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part1_11_valid,leaf_Hlawka320_advB1Span8p2Region1Part1_12_valid⟩,⟨⟨leaf_Hlawka320_advB1Span8p2Region1Part1_13_valid,leaf_Hlawka320_advB1Span8p2Region1Part1_14_valid⟩,leaf_Hlawka320_advB1Span8p2Region1Part1_15_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka320_advB1Span8p2Region1Part1 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])  (hRegion : (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]]) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka320_advB1Span8p2Region1Part1.orders model_Hlawka320_advB1Span8p2Region1Part1.signs := by
    simpa only [model_Hlawka320_advB1Span8p2Region1Part1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka320_advB1Span8p2Region1Part1.orders model_Hlawka320_advB1Span8p2Region1Part1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka320_advB1Span8p2Region1Part1.orders model_Hlawka320_advB1Span8p2Region1Part1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka320_advB1Span8p2Region1Part1.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_0_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_1_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_2_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_3_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_4_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_5_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_6_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_7_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_8_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_9_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_10_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_11_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_12_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_13_valid
    · exact cap_Hlawka320_advB1Span8p2Region1Part1_14_valid
  have hExtra : model_Hlawka320_advB1Span8p2Region1Part1.extra.eval (chartPoint p X)≤model_Hlawka320_advB1Span8p2Region1Part1.extra.bound := by
    simp only [model_Hlawka320_advB1Span8p2Region1Part1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka320_advB1Span8p2Region1Part1.signs i (model_Hlawka320_advB1Span8p2Region1Part1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka320_advB1Span8p2Region1Part1 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridAdverse375BLower320B1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span8N64,support_Hlawka320_advB1Span8p2Region1Part1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_Hlawka320_advB1Span8p2Region1Part1] using hRegion) tree_Hlawka320_advB1Span8p2Region1Part1 valid_Hlawka320_advB1Span8p2Region1Part1

end HlawkaSchatten.DiagonalCutoff4
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]]) (hRegion : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]] ∨ (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]]) : False := by
  rcases hRegion with hRegion | hRegion
  · exact middlePrimal_replay_Hlawka320_advB1Span8p2Region1Part0 p ha hb X hFrame hRegion
  · exact middlePrimal_replay_Hlawka320_advB1Span8p2Region1Part1 p ha hb X hFrame hRegion
#print axioms solution
