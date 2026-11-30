-- Prove2me | solution 1 for Hlawka320.advB0Span5p30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:08:42.68529+00:00
-- url     : https://prove2.me/submissions/5b909cfb-485e-48c3-9e1e-57a7df44e962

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
private def cap_adv320B0Span5p30_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_0_valid : cap_adv320B0Span5p30_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_1_valid : cap_adv320B0Span5p30_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_2_valid : cap_adv320B0Span5p30_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_3_valid : cap_adv320B0Span5p30_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_4_valid : cap_adv320B0Span5p30_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_5_valid : cap_adv320B0Span5p30_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_6_valid : cap_adv320B0Span5p30_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_7_valid : cap_adv320B0Span5p30_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_8_valid : cap_adv320B0Span5p30_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_9_valid : cap_adv320B0Span5p30_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p30_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p30_0_10_valid : cap_adv320B0Span5p30_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p30_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p30_0 : ChartReplay 64 46 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 545002600716423919860465180681929993976067975740621157590904546087515427517414469492634331472765783854379132923287912062598696266173181299232300177066883766819469546377196549526061290015586048616647916845319758622505258672632960870951970541848213814366460496625226306787132501343538493352813716935448451620742379750997988210874940092084698140406537971014549957341613997803333886490994623090899106109646939375752350958528275017523277276083134500749375602353538167327156735040102840313270118824617113078949011663251661865669062342644443855803716308712026598772146244436951869703161625365242287653450127784877960093887510815498204877426454680605598531653434960159936152773201543602328944752033103828205607842980419023581125139984625029715157022778982294052385292651923282150818665303861913091332284540255155989828845074457074252574476336925880896226309056431382442724863190409062731074699396268998771535197579749822803293616184988235890682184115100809585822355050972200005077454350954521416761759869054258772494108367259026752632539865328414733718898478916227427999743201389372440848876164621596342134675426419168123808477727207295349480056580912573598781802838145134285603148102419490981117462 j.val
  caps := ![cap_adv320B0Span5p30_0_0,cap_adv320B0Span5p30_0_1,cap_adv320B0Span5p30_0_2,cap_adv320B0Span5p30_0_3,cap_adv320B0Span5p30_0_4,cap_adv320B0Span5p30_0_5,cap_adv320B0Span5p30_0_6,cap_adv320B0Span5p30_0_7,cap_adv320B0Span5p30_0_8,cap_adv320B0Span5p30_0_9,cap_adv320B0Span5p30_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span5p30_0_0 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 2078496443003100993824137369040638147940234496458202675832273758371036324843743215951158005539185426888577831763540860852518904757668267013913835383356846117484091636994102584500958382966970166518615543872115627413294138619520231564354088681451776 (-976573368617695548759/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_1 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 1568806156703208706481181574947020289814115443229128248245272970770298195847957028427879386554081607393532900392773007804837222722468997270274162073675254359527758665625193505935116165696688415866105537951168075264644942701650554285137404436517120 (-990936958073759618007/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_2 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3238378304920262686828824587994254872157063944953700924712680824514659563732356707463202935487044554259653369952478685453780216134529281770538822212534095975860565862422507794911971458177165923667221559129907305922078558477875400581416817133965442 (-120914424196945176939/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_3 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 1838879703400886501730136501929991399917243263780705534970674151100799309471170474546659411740422531281620482896077409053445866428806511115678188918028981721628569780241567545789014922755223714993929892969031964139506816598177265131906002087207041 (-60158723161324258269/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_4 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 1628436334397394842353170282208054498175736291612222893552180852587599514780012182306673915949598927162061132087598230102530515933751830929108977991811111052478778227402030524698756521466850478621247267498042094364110347551541918286551281013854337 (-246193499885200814421/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_5 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3401687485511444171922597763505170871665646260677283973708571698244547436075327557882064273830943333369434926736166057561584848020813858990024648880774783654689548241879421411050666403368847399219636721920237508152202713248006663876672796346699905 (-122436001757646433767/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_6 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 1092719120762364291757605228812857747280597480549838680112006429848959219542311856598517420408968959338253031557438204519358729363852243501017205711827646695561300202182847227555975494771646122334065713332906649782231627914448868526138019019223298 (-492972794117141693391/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_7 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3130633480222818873122730587215625161912859952108949219584427058730179951687966025588437920435993446753862065416790209281877766201209469249314742522313350585007929731312735431619264776040094743728658294403373282576303581542897907254324832332664962 (-947810653504724121/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_8 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3107163033155542614211279817474980102504516968444908307238459089592380251046179203032353686081616059678619803851167562592203200457634407590417627168704892950722367116617654060439147883553196647358774623239623753084343812100125897907736258000035970 (-3688094786266029/976562500000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_9 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 2702650542278024468547967970936830069548157947954372439334290772312350524554189030358233166283160679437383044609683001767979855685074808122234851333811618444351974564646419124355202355505739821142352584718691099551292855306962937210331102889840770 (-975914432001202467/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_10 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3396066375391457875977035104007117907073511555583846053302677261285547159638106897660213625596204218548967565640938967735392214686407905030589076381650565968140638121650736556168605615224027135565403473082852036114863026164692386859062175377502338 (-488934735474254610231/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p30_0_11 : ReplayLeaf 46 11 := (decodeReplayLeaf 16 3251073058335485340217531734480419521980781124851059994425032075884744011487230895543685886254215165254697826591383985109395142415610158474251600492420554846544475664389488690448088393962907730060449781596911955201818088672099584758621791665815682 (-936119826885726633/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p30_0 : ChartTree 46 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p30_0_0)
            (.leaf leaf_adv320B0Span5p30_0_1))
          (.leaf leaf_adv320B0Span5p30_0_2))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p30_0_3)
          (.split 0 false
            (.leaf leaf_adv320B0Span5p30_0_4)
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_adv320B0Span5p30_0_5)
                    (.leaf leaf_adv320B0Span5p30_0_6))
                  (.leaf leaf_adv320B0Span5p30_0_7))
                (.leaf leaf_adv320B0Span5p30_0_8))
              (.leaf leaf_adv320B0Span5p30_0_9)))))
      (.leaf leaf_adv320B0Span5p30_0_10))
    (.leaf leaf_adv320B0Span5p30_0_11)

private theorem support_adv320B0Span5p30_0 : ∀ j, ((model_adv320B0Span5p30_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p30_0_0_valid : leaf_adv320B0Span5p30_0_0.Valid model_adv320B0Span5p30_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p30_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_1_valid : leaf_adv320B0Span5p30_0_1.Valid model_adv320B0Span5p30_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p30_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_2_valid : leaf_adv320B0Span5p30_0_2.Valid model_adv320B0Span5p30_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span5p30_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_3_valid : leaf_adv320B0Span5p30_0_3.Valid model_adv320B0Span5p30_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p30_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_4_valid : leaf_adv320B0Span5p30_0_4.Valid model_adv320B0Span5p30_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p30_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_5_valid : leaf_adv320B0Span5p30_0_5.Valid model_adv320B0Span5p30_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p30_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_6_valid : leaf_adv320B0Span5p30_0_6.Valid model_adv320B0Span5p30_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p30_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_7_valid : leaf_adv320B0Span5p30_0_7.Valid model_adv320B0Span5p30_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p30_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_8_valid : leaf_adv320B0Span5p30_0_8.Valid model_adv320B0Span5p30_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_adv320B0Span5p30_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_9_valid : leaf_adv320B0Span5p30_0_9.Valid model_adv320B0Span5p30_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span5p30_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_10_valid : leaf_adv320B0Span5p30_0_10.Valid model_adv320B0Span5p30_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p30_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p30_0_11_valid : leaf_adv320B0Span5p30_0_11.Valid model_adv320B0Span5p30_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span5p30_0_11 (by decide +kernel)

private theorem valid_adv320B0Span5p30_0 : tree_adv320B0Span5p30_0.Valid model_adv320B0Span5p30_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p30_0_0_valid,leaf_adv320B0Span5p30_0_1_valid⟩,leaf_adv320B0Span5p30_0_2_valid⟩,⟨leaf_adv320B0Span5p30_0_3_valid,⟨leaf_adv320B0Span5p30_0_4_valid,⟨⟨⟨⟨leaf_adv320B0Span5p30_0_5_valid,leaf_adv320B0Span5p30_0_6_valid⟩,leaf_adv320B0Span5p30_0_7_valid⟩,leaf_adv320B0Span5p30_0_8_valid⟩,leaf_adv320B0Span5p30_0_9_valid⟩⟩⟩⟩,leaf_adv320B0Span5p30_0_10_valid⟩,leaf_adv320B0Span5p30_0_11_valid⟩

theorem middlePrimal_replay_adv320B0Span5p30_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p30_0.orders model_adv320B0Span5p30_0.signs := by
    simpa only [model_adv320B0Span5p30_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p30_0.orders model_adv320B0Span5p30_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p30_0.orders model_adv320B0Span5p30_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p30_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p30_0_0_valid
    · exact cap_adv320B0Span5p30_0_1_valid
    · exact cap_adv320B0Span5p30_0_2_valid
    · exact cap_adv320B0Span5p30_0_3_valid
    · exact cap_adv320B0Span5p30_0_4_valid
    · exact cap_adv320B0Span5p30_0_5_valid
    · exact cap_adv320B0Span5p30_0_6_valid
    · exact cap_adv320B0Span5p30_0_7_valid
    · exact cap_adv320B0Span5p30_0_8_valid
    · exact cap_adv320B0Span5p30_0_9_valid
    · exact cap_adv320B0Span5p30_0_10_valid
  have hExtra : model_adv320B0Span5p30_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p30_0.extra.bound := by
    simp only [model_adv320B0Span5p30_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p30_0.signs i (model_adv320B0Span5p30_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p30_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p30_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p30_0 valid_adv320B0Span5p30_0

private def model_adv320B0Span5p30_1 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p30_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 124296870125601478877738378252092363643473979147826182458276584944429433187734922592507833670584808329251585730198610522248962383931942497326437397213692329036943406060875157744837899819508729487763455384549101817857 (-913020026785475678987/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p30_1 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p30_1_0

private theorem support_adv320B0Span5p30_1 : ∀ j, ((model_adv320B0Span5p30_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p30_1_0_valid : leaf_adv320B0Span5p30_1_0.Valid model_adv320B0Span5p30_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p30_1_0 (by decide +kernel)

private theorem valid_adv320B0Span5p30_1 : tree_adv320B0Span5p30_1.Valid model_adv320B0Span5p30_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p30_1_0_valid

theorem middlePrimal_replay_adv320B0Span5p30_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p30_1.orders model_adv320B0Span5p30_1.signs := by
    simpa only [model_adv320B0Span5p30_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p30_1.orders model_adv320B0Span5p30_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p30_1.orders model_adv320B0Span5p30_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p30_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p30_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p30_1.extra.bound := by
    simp only [model_adv320B0Span5p30_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p30_1.signs i (model_adv320B0Span5p30_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p30_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p30_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p30_1 valid_adv320B0Span5p30_1

private def model_adv320B0Span5p30_2 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p30_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 124296870125601478877738378252092363643473979147826182458276584971366014955869713722431862845437869925452990460657608343033170993775391118121113300754742410354652289855830012939220462877151055768916180293461622370338 (-913020022307649936987/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p30_2 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p30_2_0

private theorem support_adv320B0Span5p30_2 : ∀ j, ((model_adv320B0Span5p30_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p30_2_0_valid : leaf_adv320B0Span5p30_2_0.Valid model_adv320B0Span5p30_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p30_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p30_2_0 (by decide +kernel)

private theorem valid_adv320B0Span5p30_2 : tree_adv320B0Span5p30_2.Valid model_adv320B0Span5p30_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p30_2_0_valid

theorem middlePrimal_replay_adv320B0Span5p30_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p30_2.orders model_adv320B0Span5p30_2.signs := by
    simpa only [model_adv320B0Span5p30_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p30_2.orders model_adv320B0Span5p30_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p30_2.orders model_adv320B0Span5p30_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p30_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p30_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p30_2.extra.bound := by
    simp only [model_adv320B0Span5p30_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p30_2.signs i (model_adv320B0Span5p30_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p30_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p30_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p30_2 valid_adv320B0Span5p30_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p30_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p30_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p30_2 p ha hb X h

#print axioms solution
