-- Prove2me | solution 1 for Hlawka320.advB0Span5p63
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:34:40.920567+00:00
-- url     : https://prove2.me/submissions/938a4e2e-10a6-4cc9-920f-52a2751e466d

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
private def cap_adv320B0Span5p63_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_0_valid : cap_adv320B0Span5p63_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_1_valid : cap_adv320B0Span5p63_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_2_valid : cap_adv320B0Span5p63_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_3_valid : cap_adv320B0Span5p63_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_4_valid : cap_adv320B0Span5p63_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_5_valid : cap_adv320B0Span5p63_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_6_valid : cap_adv320B0Span5p63_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p63_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_0_7_valid : cap_adv320B0Span5p63_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p63_0 : ChartReplay 64 35 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 368743618420271638901139755653967331175955974371010986245930586431711139004797977611634075176078734893686029463715276027357795978108707832173848216763652067897496371471942906567806061599786660858165709565780175985037670681705011878966262376162714265324835180350881168340624364007058888944025954463997939183271761123325290902195823318100413566999615847482239198568982799049870339595522307104360811334382320212107499394734625954980437228490695527193006412412724701040300324589369590399286072992704036810969770152763882258057223378585216046033651579289034091088567089391967918525997425743377200504782044204457959272136853158800874114422784333484549298091128550212330525973288774985729858519536833383533532320937933863022046941710405288773474493529836499506379496246652504187617571697359140993747879450100122438825606951138186591777232040949064980422293466387890670122311499885525266437339533418187668769673564 j.val
  caps := ![cap_adv320B0Span5p63_0_0,cap_adv320B0Span5p63_0_1,cap_adv320B0Span5p63_0_2,cap_adv320B0Span5p63_0_3,cap_adv320B0Span5p63_0_4,cap_adv320B0Span5p63_0_5,cap_adv320B0Span5p63_0_6,cap_adv320B0Span5p63_0_7]
  extra := asRow 0 0

private def leaf_adv320B0Span5p63_0_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3453902127889119822996422432502854518081814032907685248247547297950408496332556736572926849407291272331803245892716539837851186351017140880194652956091555415504047468948084367115108024815827415701632510542786263713537438849876020023919868842946690 (-12431534693994639/3125000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_0_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3256855633383087011635323987299773310869942969010821774742734703685794100418603639705779284059475190954031822572392248253674966690022783080971114455510186098784534815048623318364741245563868811792647391757191237010986466124988784531664805733503106 (-93778485675590643/25000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_0_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3355540788361551786691903474985301189224501764383223943241977484295541175970549812485674899799112266581475208802764753584395977641043415133095417141903538830433911907117482423346426319208578940967115888466126283334604988662978408020139990397419779 (-193240085954431851/50000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_0_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3444465428838436908409922518977691418304278495035510527204878998049903459325190000438833319923701359465259398669589093022223411262812962338210205128940419002626753139158416989337432977633436334210434252443466644374272749377102103033731277212287237 (-495902780793412491/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_0_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3423890176334669036698429730371195704846959504836096836481044272674426216004104869686183912831118397986265821220094897873317233562135785376925033960255702459891206906755561111763429161006826321304321649670382573840984666690785424452309588009222406 (-985881083450836617/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_0_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3439688916515327906815073341867523500496319265593002087056933941448475900626244556033186844304965962387481528057400070726365154006941092794538264663573113902552625662200315452934133342057075596243020658470583531384218419943191494485856404883378439 (-1980860377767563440623/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p63_0 : ChartTree 35 8 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv320B0Span5p63_0_0)
          (.leaf leaf_adv320B0Span5p63_0_1))
        (.leaf leaf_adv320B0Span5p63_0_2))
      (.leaf leaf_adv320B0Span5p63_0_3))
    (.split 0 true
      (.leaf leaf_adv320B0Span5p63_0_4)
      (.leaf leaf_adv320B0Span5p63_0_5))

private theorem support_adv320B0Span5p63_0 : ∀ j, ((model_adv320B0Span5p63_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p63_0_0_valid : leaf_adv320B0Span5p63_0_0.Valid model_adv320B0Span5p63_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p63_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_0_1_valid : leaf_adv320B0Span5p63_0_1.Valid model_adv320B0Span5p63_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p63_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_0_2_valid : leaf_adv320B0Span5p63_0_2.Valid model_adv320B0Span5p63_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p63_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_0_3_valid : leaf_adv320B0Span5p63_0_3.Valid model_adv320B0Span5p63_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p63_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_0_4_valid : leaf_adv320B0Span5p63_0_4.Valid model_adv320B0Span5p63_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p63_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_0_5_valid : leaf_adv320B0Span5p63_0_5.Valid model_adv320B0Span5p63_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p63_0_5 (by decide +kernel)

private theorem valid_adv320B0Span5p63_0 : tree_adv320B0Span5p63_0.Valid model_adv320B0Span5p63_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p63_0_0_valid,leaf_adv320B0Span5p63_0_1_valid⟩,leaf_adv320B0Span5p63_0_2_valid⟩,leaf_adv320B0Span5p63_0_3_valid⟩,⟨leaf_adv320B0Span5p63_0_4_valid,leaf_adv320B0Span5p63_0_5_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p63_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p63_0.orders model_adv320B0Span5p63_0.signs := by
    simpa only [model_adv320B0Span5p63_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p63_0.orders model_adv320B0Span5p63_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p63_0.orders model_adv320B0Span5p63_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p63_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p63_0_0_valid
    · exact cap_adv320B0Span5p63_0_1_valid
    · exact cap_adv320B0Span5p63_0_2_valid
    · exact cap_adv320B0Span5p63_0_3_valid
    · exact cap_adv320B0Span5p63_0_4_valid
    · exact cap_adv320B0Span5p63_0_5_valid
    · exact cap_adv320B0Span5p63_0_6_valid
    · exact cap_adv320B0Span5p63_0_7_valid
  have hExtra : model_adv320B0Span5p63_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p63_0.extra.bound := by
    simp only [model_adv320B0Span5p63_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p63_0.signs i (model_adv320B0Span5p63_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p63_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p63_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p63_0 valid_adv320B0Span5p63_0
private def cap_adv320B0Span5p63_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p63_1_5_valid : cap_adv320B0Span5p63_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p63_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p63_1 : ChartReplay 64 52 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 84618031299777862522361972449577698143578179481646147399322392033739054363463760686332313562349198972859359909600046101983009980124172898823724246085272751946185439489116864848560859805627108838329735745706260325548874463487312648955012971355832855103770555571377698028103098322800192363233641428331947271999029819137389665173355227723564233374732833499650123564064829166049654182613338517375952553140781572092442901667961588276038984844030739126520156445411752006076423845454103889275529642712574628364234894833683885728348229593682479294294729742996973000183555763291750384083681490241566903524712963966786322445586967016715847926818738977174599746012500950094028587314374956464894062937887223004261804288862776144464702242404349152191991341416330140221211777160757103578867112036880297004090931480754961813718083641556326561645179727855730195703551764558913362274022913123345493850533572879622769108357613647570335492290241215402308434755121901622064532977598275284543292515530380966759717479597912249958706574173154500138759886093845382428579108238302608946942651935352470837104121654994452827021292857368151861609323445408526374380841800479277873127962864797307069718925393807173345289850208793287954721890936394130602531567610086212052208574585809032613434905339001917235954210415424739355757462381764528546731945832252239647224290118738205 j.val
  caps := ![cap_adv320B0Span5p63_0_0,cap_adv320B0Span5p63_0_3,cap_adv320B0Span5p63_0_2,cap_adv320B0Span5p63_0_5,cap_adv320B0Span5p63_0_4,cap_adv320B0Span5p63_1_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p63_1_0 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3453908066589473871656782690907099490280368075464096399835639594323626201338228510099281814353309555021880556657429131307389568911410653833389755254181621733123799011135570843632640574467883322549883486030726203571379170740645587585615088457548032 (-1989048954040734267009/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_1 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3291351798596717881642873477503904306605783948510709013217259995325790040092760296358775360450431765199962669672755622064686969418210738290685082799937107079935354679438648574852256272425719042045588979636769916228262333082854348106573900512166144 (-236929436560954593/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_2 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3379050748623728989479923262262863696242047166537409117507340904695610175441578488844122378745167301882467603903170705336616937245852293291333721563468132307775455352388469705838195569598774941281365782716061562312387532278117685970194007467053185 (-486484977435148911/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_3 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3432979122804517725715285057800860682893994891811312656119432340394784760876215739966105006359922537325093583132850221357078641106291330016950077775634129218101292331792768267715369555029310478184813627779667678457211456949105383271725947865989379 (-988498190505202311/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_4 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3163512495654888342229599033211194233234157701795634943448837613672054708031813492165405507304026003260507579819622217683411409796066660272664843349756961843096920188555383903114421892649285432891688543429782548233321463718474645997512606615929091 (-56931716796112269201/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_5 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3450437365077159433891942326099491823709564235060233392165548056662993322945981747035384340924233549457274346934158312657282391863141454446813874205506633404866912832573637709207892964451858786395995203278598232267392916686250192606675020958134407 (-993525129118993929/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_6 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3421660376680154407235864043840977794267882414437878156057422673249802910527032070494872814697886864382613102870348035841461679433778883259578589476894309483497555049707048509102123530812420752143711847355714948442818199143434600372056942491402497 (-1970478086045339744517/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_7 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 3356791093161579245853209722435878783385694103648450750126678832839477080872222247266004718572254064421827771975648872132473202673846035958178586833359857419494267582011061933676781534630422428910094198213838352612643900168189081091210845351346307 (-389912440721189905641/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_8 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2709288759021407287892561559999957137155047689976439757594161046354589877988899376455827325566333677131208211007123302162643920848346288001364582394442007974225037126442793207177074724281764617304557209777131571559955694415808928791611373987295493 (-1988957403425621919711/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_9 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2827610148580517511857241169189664646311105193411589718864597963159361034228909137679912968602160656020642870355773009445492881886798432794515046229747316251065223350653776585081691361200806354892367901306573997474370216530349951009220101544878209 (-78043057200007864869/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_10 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2737996462580946262547881102012046381771851348299853060815665675022055190148885215109485645629030416133809466220304361910205341044682825508205463314350966681507877874856026170768137493062138023939682429040092589606626646057893063842610419657089160 (-1952177015309593566963/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p63_1_11 : ReplayLeaf 52 6 := (decodeReplayLeaf 16 2804401968065290117297992835754598187181986409995141264877972457784509192556395316031076440733476057713481462647752140864626496619621452610066465835724698461780015432151805818687780462922712114209742947083877828108859258010213063142677506347959045 (-494061036747475881/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p63_1 : ChartTree 52 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv320B0Span5p63_1_0)
            (.leaf leaf_adv320B0Span5p63_1_1))
          (.leaf leaf_adv320B0Span5p63_1_2))
        (.split 2 true
          (.leaf leaf_adv320B0Span5p63_1_3)
          (.leaf leaf_adv320B0Span5p63_1_4)))
      (.split 1 true
        (.leaf leaf_adv320B0Span5p63_1_5)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv320B0Span5p63_1_6)
            (.split 0 true
              (.leaf leaf_adv320B0Span5p63_1_7)
              (.leaf leaf_adv320B0Span5p63_1_8)))
          (.leaf leaf_adv320B0Span5p63_1_9))))
    (.split 2 true
      (.leaf leaf_adv320B0Span5p63_1_10)
      (.leaf leaf_adv320B0Span5p63_1_11))

private theorem support_adv320B0Span5p63_1 : ∀ j, ((model_adv320B0Span5p63_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p63_1_0_valid : leaf_adv320B0Span5p63_1_0.Valid model_adv320B0Span5p63_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p63_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_1_valid : leaf_adv320B0Span5p63_1_1.Valid model_adv320B0Span5p63_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p63_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_2_valid : leaf_adv320B0Span5p63_1_2.Valid model_adv320B0Span5p63_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p63_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_3_valid : leaf_adv320B0Span5p63_1_3.Valid model_adv320B0Span5p63_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_adv320B0Span5p63_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_4_valid : leaf_adv320B0Span5p63_1_4.Valid model_adv320B0Span5p63_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p63_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_5_valid : leaf_adv320B0Span5p63_1_5.Valid model_adv320B0Span5p63_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p63_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_6_valid : leaf_adv320B0Span5p63_1_6.Valid model_adv320B0Span5p63_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p63_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_7_valid : leaf_adv320B0Span5p63_1_7.Valid model_adv320B0Span5p63_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p63_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_8_valid : leaf_adv320B0Span5p63_1_8.Valid model_adv320B0Span5p63_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span5p63_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_9_valid : leaf_adv320B0Span5p63_1_9.Valid model_adv320B0Span5p63_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p63_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_10_valid : leaf_adv320B0Span5p63_1_10.Valid model_adv320B0Span5p63_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p63_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p63_1_11_valid : leaf_adv320B0Span5p63_1_11.Valid model_adv320B0Span5p63_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p63_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_adv320B0Span5p63_1_11 (by decide +kernel)

private theorem valid_adv320B0Span5p63_1 : tree_adv320B0Span5p63_1.Valid model_adv320B0Span5p63_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p63_1_0_valid,leaf_adv320B0Span5p63_1_1_valid⟩,leaf_adv320B0Span5p63_1_2_valid⟩,⟨leaf_adv320B0Span5p63_1_3_valid,leaf_adv320B0Span5p63_1_4_valid⟩⟩,⟨leaf_adv320B0Span5p63_1_5_valid,⟨⟨leaf_adv320B0Span5p63_1_6_valid,⟨leaf_adv320B0Span5p63_1_7_valid,leaf_adv320B0Span5p63_1_8_valid⟩⟩,leaf_adv320B0Span5p63_1_9_valid⟩⟩⟩,⟨leaf_adv320B0Span5p63_1_10_valid,leaf_adv320B0Span5p63_1_11_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p63_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p63_1.orders model_adv320B0Span5p63_1.signs := by
    simpa only [model_adv320B0Span5p63_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p63_1.orders model_adv320B0Span5p63_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p63_1.orders model_adv320B0Span5p63_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p63_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p63_0_0_valid
    · exact cap_adv320B0Span5p63_0_3_valid
    · exact cap_adv320B0Span5p63_0_2_valid
    · exact cap_adv320B0Span5p63_0_5_valid
    · exact cap_adv320B0Span5p63_0_4_valid
    · exact cap_adv320B0Span5p63_1_5_valid
  have hExtra : model_adv320B0Span5p63_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p63_1.extra.bound := by
    simp only [model_adv320B0Span5p63_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p63_1.signs i (model_adv320B0Span5p63_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p63_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p63_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p63_1 valid_adv320B0Span5p63_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p63_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p63_1 p ha hb X h

#print axioms solution
