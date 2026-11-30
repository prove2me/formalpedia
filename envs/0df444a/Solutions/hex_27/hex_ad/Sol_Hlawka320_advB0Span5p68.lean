-- Prove2me | solution 1 for Hlawka320.advB0Span5p68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:45:57.913266+00:00
-- url     : https://prove2.me/submissions/7c4f17d0-f065-4cf0-bd2c-c19d5cdd92f3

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
private def cap_adv320B0Span5p68_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_0_valid : cap_adv320B0Span5p68_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_1_valid : cap_adv320B0Span5p68_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1462393/100000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_2_valid : cap_adv320B0Span5p68_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_3_valid : cap_adv320B0Span5p68_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_4_valid : cap_adv320B0Span5p68_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_5_valid : cap_adv320B0Span5p68_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_6_valid : cap_adv320B0Span5p68_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_7_valid : cap_adv320B0Span5p68_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_8_valid : cap_adv320B0Span5p68_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_9_valid : cap_adv320B0Span5p68_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p68_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p68_0_10_valid : cap_adv320B0Span5p68_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p68_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p68_0 : ChartReplay 64 31 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 7014193768836742433372435338913273636822160671429420426479587553552388768824284004006976311475072513260321250213218479974774081270283824582261827955334473322335970161487220104921174669522496057887835283969563155093149678635116868748340421014825859488487426779203423401711082757016755164418985125279449873121318082746991942019298349375693499855764573547382654173708543849491445574105628725238970809057900362518239375946614567740310625849146104017618347746136354599348102563776602243052312551872704359781671595775879957386424460663432031052573328423971215417248958397765995864868996542152014313063588684143389167464034174137995081260452874252120929576527619485992071515874505790925328496858760582141351004503700502696788704931541053233056076910682407484536877804477706310448598017536519622690358764475175 j.val
  caps := ![cap_adv320B0Span5p68_0_0,cap_adv320B0Span5p68_0_1,cap_adv320B0Span5p68_0_2,cap_adv320B0Span5p68_0_3,cap_adv320B0Span5p68_0_4,cap_adv320B0Span5p68_0_5,cap_adv320B0Span5p68_0_6,cap_adv320B0Span5p68_0_7,cap_adv320B0Span5p68_0_8,cap_adv320B0Span5p68_0_9,cap_adv320B0Span5p68_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span5p68_0_0 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3847610013020754926852788792839311947006525791470682858253008248158284475405541033818936936749856293025747289595402127730614512699368602489113005272556169332942889218647616138302355609143932221409736325866716629425300126543393192036680253034922240 (-497197078401971/125000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_1 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3256697033617923372585862869277027662738614575083595497661336155259532101946966919698634276402475437878667868750338020777887650550301548727569819060822438207572663266583254763770065936658825232840380886518835874208453953941726281883196042806755584 (-468869591126572737/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_2 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3263220748050966977616666300605812472877425391569979227593346078388605262286146134631432077829669481434522634660963128897858693323359332759595450665468959894727122065771909802160804449688164406606331593437995007435327082804036371223529781279862914 (-469808819673675477/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_3 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3295221903754789169617380546538335191452113654951047012126610183567284187878237171039889520374067648236424750819146615302437306031939194044945119560945017098931143411264777854729824527098448105511300300692483672275799282984245907510463359865258241 (-948832123755565928307/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_4 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3294153536770439615262675092603109316627581695523268118421491549121713445803171290680308092818458664690226210507142351673251510798867761675638398247582209530680615276545830475373786748932036060279025183150253037788662151209821393026846302301184128 (-237131121107618619273/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_5 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3290793065871718970475918356302565981257590227203426096964970192716755626400339090273288723951941136679498348333885292881774161649528107246791416643802482231472610565028901043274182386485074897499236621752550899861834258813028393171390406119395456 (-3790227510132633/1000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_6 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3169319164114015279862931542635439848200352602653616645649007747585945556116448130992121469259540495935528422808187859979411684252424717229175518622954743554311937130491022399524127498977681032651895294245982062755070343158309155351139795962953856 (-456289727529487311/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_7 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3115901413975969571314132816924632030017793425956595946947494541101519025943755411609955684024046449941633960131553392291703824904632093184620391625565655575135011284995430767687682553333301872746193543119535612966535847759038339472393168686350598 (-17943964947542007/5000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_8 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3118931114893114608249167050046495384568271403022037936350754029541802902918353732081745132050577814025727636165572400431639188406054151665834523307309219839118493381749817915797497700553738639402326687816829117127818805205643229721262570744008832 (-224517656087530461/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_9 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3222575709793759686742662160433029880683895959086950150881470282487664925372019561447936888274737381150057502981823115848456690430468258929895403280427157987550571166583308937115832903672208524692836965208503803744581253522689150700268143314772096 (-927914228280244887/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_10 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3210161429735620004329193372362238435228860151900690646202541127281042742049803860727677174804014951481015915014606946437912484902526561621392895481694998329963008272976184826955737005780879061871467431572666928040783465713033427878430080040304770 (-924339666532553859/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p68_0_11 : ReplayLeaf 31 11 := (decodeReplayLeaf 16 3245647274153906043707598162235987058932873575780158951364834316510883261741608201037243771355727357086383474672954880022477172889959090261609850867239051913807765102042643292157556324549908849423931839750607791921396010254841865443037877257867396 (-186911499330134859/50000000000000000:ℚ) true)

private def tree_adv320B0Span5p68_0 : ChartTree 31 11 :=
  .split 1 false
    (.split 0 true
      (.split 2 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.split 2 false
                (.split 0 false
                  (.split 1 false
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_adv320B0Span5p68_0_0)
                        (.leaf leaf_adv320B0Span5p68_0_1))
                      (.leaf leaf_adv320B0Span5p68_0_2))
                    (.leaf leaf_adv320B0Span5p68_0_3))
                  (.leaf leaf_adv320B0Span5p68_0_4))
                (.leaf leaf_adv320B0Span5p68_0_5))
              (.leaf leaf_adv320B0Span5p68_0_6))
            (.leaf leaf_adv320B0Span5p68_0_7))
          (.leaf leaf_adv320B0Span5p68_0_8))
        (.leaf leaf_adv320B0Span5p68_0_9))
      (.leaf leaf_adv320B0Span5p68_0_10))
    (.leaf leaf_adv320B0Span5p68_0_11)

private theorem support_adv320B0Span5p68_0 : ∀ j, ((model_adv320B0Span5p68_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p68_0_0_valid : leaf_adv320B0Span5p68_0_0.Valid model_adv320B0Span5p68_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B0Span5p68_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_1_valid : leaf_adv320B0Span5p68_0_1.Valid model_adv320B0Span5p68_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span5p68_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_2_valid : leaf_adv320B0Span5p68_0_2.Valid model_adv320B0Span5p68_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p68_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_3_valid : leaf_adv320B0Span5p68_0_3.Valid model_adv320B0Span5p68_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p68_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_4_valid : leaf_adv320B0Span5p68_0_4.Valid model_adv320B0Span5p68_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 false true) leaf_adv320B0Span5p68_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_5_valid : leaf_adv320B0Span5p68_0_5.Valid model_adv320B0Span5p68_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span5p68_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_6_valid : leaf_adv320B0Span5p68_0_6.Valid model_adv320B0Span5p68_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p68_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_7_valid : leaf_adv320B0Span5p68_0_7.Valid model_adv320B0Span5p68_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p68_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_8_valid : leaf_adv320B0Span5p68_0_8.Valid model_adv320B0Span5p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p68_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_9_valid : leaf_adv320B0Span5p68_0_9.Valid model_adv320B0Span5p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B0Span5p68_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_10_valid : leaf_adv320B0Span5p68_0_10.Valid model_adv320B0Span5p68_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span5p68_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p68_0_11_valid : leaf_adv320B0Span5p68_0_11.Valid model_adv320B0Span5p68_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p68_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B0Span5p68_0_11 (by decide +kernel)

private theorem valid_adv320B0Span5p68_0 : tree_adv320B0Span5p68_0.Valid model_adv320B0Span5p68_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span5p68_0_0_valid,leaf_adv320B0Span5p68_0_1_valid⟩,leaf_adv320B0Span5p68_0_2_valid⟩,leaf_adv320B0Span5p68_0_3_valid⟩,leaf_adv320B0Span5p68_0_4_valid⟩,leaf_adv320B0Span5p68_0_5_valid⟩,leaf_adv320B0Span5p68_0_6_valid⟩,leaf_adv320B0Span5p68_0_7_valid⟩,leaf_adv320B0Span5p68_0_8_valid⟩,leaf_adv320B0Span5p68_0_9_valid⟩,leaf_adv320B0Span5p68_0_10_valid⟩,leaf_adv320B0Span5p68_0_11_valid⟩

theorem middlePrimal_replay_adv320B0Span5p68_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p68_0.orders model_adv320B0Span5p68_0.signs := by
    simpa only [model_adv320B0Span5p68_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p68_0.orders model_adv320B0Span5p68_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p68_0.orders model_adv320B0Span5p68_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p68_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p68_0_0_valid
    · exact cap_adv320B0Span5p68_0_1_valid
    · exact cap_adv320B0Span5p68_0_2_valid
    · exact cap_adv320B0Span5p68_0_3_valid
    · exact cap_adv320B0Span5p68_0_4_valid
    · exact cap_adv320B0Span5p68_0_5_valid
    · exact cap_adv320B0Span5p68_0_6_valid
    · exact cap_adv320B0Span5p68_0_7_valid
    · exact cap_adv320B0Span5p68_0_8_valid
    · exact cap_adv320B0Span5p68_0_9_valid
    · exact cap_adv320B0Span5p68_0_10_valid
  have hExtra : model_adv320B0Span5p68_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p68_0.extra.bound := by
    simp only [model_adv320B0Span5p68_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p68_0.signs i (model_adv320B0Span5p68_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p68_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p68_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p68_0 valid_adv320B0Span5p68_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p68_0 p ha hb X h

#print axioms solution
