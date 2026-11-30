-- Prove2me | solution 1 for Hlawka320.advB0Span5p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:16:31.948826+00:00
-- url     : https://prove2.me/submissions/ade65e3a-aff2-44af-be67-9e0c10dbed29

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
private def cap_adv320B0Span5p10_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_0_valid : cap_adv320B0Span5p10_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_1_valid : cap_adv320B0Span5p10_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_2_valid : cap_adv320B0Span5p10_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_3_valid : cap_adv320B0Span5p10_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_4_valid : cap_adv320B0Span5p10_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_5_valid : cap_adv320B0Span5p10_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2136837773077/2500000000000:ℚ),(3856957/12500000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_6_valid : cap_adv320B0Span5p10_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976833640209/10000000000000:ℚ),(13077109/25000000:ℚ),(1870653/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_7_valid : cap_adv320B0Span5p10_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_8_valid : cap_adv320B0Span5p10_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_9_valid : cap_adv320B0Span5p10_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_10_valid : cap_adv320B0Span5p10_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_0_11_valid : cap_adv320B0Span5p10_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p10_0 : ChartReplay 64 87 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 104215740851679279904943022413180804484969500775639023047099738450777094874984202555826962138058216711600666674555391882535467944145703664924466042627572885664159231156952148371177508002584467348116855642055102552437731452828923024388259483715746520514263783571213492454499781614475914951723302520489984905129721727941094920644324028546589998746262300887991442053792560731772308871841137400057178017182991906212222923382559520058260359557004208725279796413047494252007563178652213173198820975608011384291382808510960205775378272374359060867163594391066212195849359026535965001876236805805237515083057506817392820872004581723425020748968662559019248208022622707349301425740291314776292585827131025715949270384061521257924790933591608828432363662843625645992397994105681398455200182340673657926988232713667482433447456600488759603849286776633424957312867480075664632209702047881532611932814947474244756666588429109701507057834600067612882927186625809482751077606847805469479801735687379891189973527764478072699948433687606102207647904774395985987139639146419222280700972682743700455585165657522813240047476190731923936155962245121506179930918499687659242183584248435370400694465784571412699274809653372803863723646039072975173196587496372982094757514633392846923125568261617912349188319877262477695056736786404902597311275942968427207669623524538816724259950471058990752200069106372903247406933913950959766494232148797195204185988678209998512699720434787841403804022304766602707815965408555466307384720823334264826522233018847897655535920259402339731147328289664663068559410897265472296817936500346459164472407840797516952223410211872735198225882175281178393990096772547706603427453755935944208101009489447575718035541728304234759711402922192776687301639273609438130875218340001488841876557871790071347883251969859577164213706578987708199814044722181121508190846022300444142359623732955637359992694090858615710234057709932696336054639909577757426941339551080464027590191830503280618924609566685461980710180406721337616104315457221584014044827246236507191296016918311891797127226568701394620041666024455377534230395214703249095644081916357344204898166953049127267212599534969294234680992706233969632779104641321873699976497517000184710367418476678058988658 j.val
  caps := ![cap_adv320B0Span5p10_0_0,cap_adv320B0Span5p10_0_1,cap_adv320B0Span5p10_0_2,cap_adv320B0Span5p10_0_3,cap_adv320B0Span5p10_0_4,cap_adv320B0Span5p10_0_5,cap_adv320B0Span5p10_0_6,cap_adv320B0Span5p10_0_7,cap_adv320B0Span5p10_0_8,cap_adv320B0Span5p10_0_9,cap_adv320B0Span5p10_0_10,cap_adv320B0Span5p10_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_0_0 : ReplayLeaf 87 12 := (decodeReplayLeaf 11 1786816541605260113395944750019459883266775251636789664772917493109730039879491250868234118646179628411582947945085839518083558475476386178008982923362183303256565547264 (-24851934815045582847/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_1 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 3098945096070989029020923023478061359894220845872525753662999330352065295368674502552444030754747808333658676290039450280048818219548024328851763615089609454764745753892546939704756725994977558482429429833504173862573710606113856090847303418183936 (-124024112023005201423/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_2 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 3078821705732773536698155091118056773646449772820210315797660290453375434788663040927074355429386785773397026384959126040118997840887730469881036148661325705698479595130068205937412654135663106392441199219943944168846158455813154692507437336559874 (-1982010406993367617587/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_3 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 3024813549801173401652501710927327454040952025560580202205057425728153169621530208677075861881813141074011203176352964594724315704071258981317772738697946535349873002899938033444338178437773072517552951213231919335960244811438649256035241566650498 (-62012846024196380031/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_4 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 3048547122969233743690612756811983062967395793976271565842181060190685449677257412464208188178064911052600198316201274349499547165555442548034379922936591138293414749911302516063022573047969401081770283597202401857223722718056983664002179514695941 (-7936009562055831/2000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_5 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2990102757872983747685935959079711079026586599803802261689465673526792627923426780127297812697084596256883091175535772417608918332973488231578229776995835538264375769788995126986244993728810326085540480341134601464531715302428995297391859773296900 (-39492815068260604767/10000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_6 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 3001086097661985966811997112118944939935620104587178930919636986588689271790340061865623216394768623071945720628129917262001082570050816202229202388755485503523165515143494425528457558639427960239874296777752977751189880725271628610181210162528516 (-990649220923919751/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_7 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2874831776541465792381181681846300428642596145934323657601199207442182968481925146220391933512712017001556788543819278958663095730952924225654689925310566583176330268244585158118755567211800044370688311095616132715374610479794792370365818200858886 (-987500308072258476261/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_8 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2939998672297971409374085250487102756339615174985386221102021526579202618433295867402110751051720872559903381910412021984951661894210466483077160430370323954185504362588920842188259524740260308131571432492480723953320135996209590211171701462237313 (-1979038231380347993283/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_9 : ReplayLeaf 87 12 := (decodeReplayLeaf 11 2264335849246931619438378529997163072958822938900364558068646919297616952004654142465590360493923716008357154708731741839550874366728747964256096217681265401222857949448 (-61889544249798935481/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_10 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 1152786287824286334734325295631022072394718071070134727594927452096934951203785598585766062510366326628351505136596655033944691122583622637060263676570536829162821988499732229420567685699783731213062553772185498374082214180919779159485444602396928 (-384526430268728408979/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_11 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 1746948569822713366996270170505622959181275424594570397891852397390922553871576462398087117901835179512920782201671404609989188964341636538974139572278794649118006474006334690260465035163151283060734490330167768610086785349867930457827753167880448 (-483945047710304661/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_12 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2835571158733953333726616637053821143420724254122946646184610291289764568133671615765735623647439600246316083968441892559932794225174395459483136979707957060300937854976434554803104059792204157521333209750388475107786521046347141603669877495255298 (-191743106496825831567/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_13 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2411344605044831744342670021711308489513283526337392865958251940699046879517959596194634460876615757995827180783658191463452843573776149340390032569614730398429379526537071471521746815254391101757612427904519996779147644601982241390085297979195650 (-1988113578169565668059/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_14 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 1064632610469270953426109910251473011050235526758760134044761385329651819737852085663496313711877230369550455129948876273758750076254979281739440531982138897444065127281395195441892851014012657850606960012396181653260303773599974706473805790367874 (-1922865466752778754211/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_15 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 1779639161753191209130386642845795465193320200267937605900069411086929977659387777787747113306745889593890215722375975984301648035751280440486828072175257267708342926467709936454165821547915483358148741439884078258294365773442548740842013254680842 (-968037937050797697921/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_16 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2844955034607800214243817874245950420266179609967417906460398456369967375395413148333939696737084062071005644056067894461393182605272902885544127105025300433261756622653759901677198359418448012353391832121809685975072588838479847524281636359536769 (-1919414691165732708573/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_17 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2457655007158437120309029403960144952879589056568405134712569841310377162443445024721426900347322619516286802168747147060961333072070765221058089251246987549516537932763429767321642017876639025903410499207930433006585709742173330227883730384924938 (-993953156123694231909/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_18 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 1116729676998703409819159835153482956297864342103249721863256331430006112754545451505012128767047157275075461889122426723693797559139842548214855569020219952225625951554788083237678282887584035998978671376766756435604810470287992652007231913283714 (-61044740973864023721/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_19 : ReplayLeaf 87 12 := (decodeReplayLeaf 16 2139886195099624970066680150979986967010934232656284094811388356554933430698205093627769373146132838601265693663542123709114844654212423121561243856108735243832618023559184873637692384084477434142486877818606273830588245094520484141289203043074314 (-59043557407396713/15625000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_0_20 : ReplayLeaf 87 12 := (decodeReplayLeaf 12 14175037216535786947483124078592730216787209762267699687798096930821583602524430915048398395968063712468659416546354695338392255048417079582478820387279633960217686194319133819717296257 (-122263899142951885467/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_0 : ChartTree 87 12 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p10_0_0)
          (.leaf leaf_adv320B0Span5p10_0_1))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p10_0_2)
          (.split 0 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p10_0_3)
                (.leaf leaf_adv320B0Span5p10_0_4))
              (.split 1 false
                (.leaf leaf_adv320B0Span5p10_0_5)
                (.leaf leaf_adv320B0Span5p10_0_6)))
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p10_0_7)
                (.leaf leaf_adv320B0Span5p10_0_8))
              (.leaf leaf_adv320B0Span5p10_0_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p10_0_10)
          (.leaf leaf_adv320B0Span5p10_0_11))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p10_0_12)
          (.leaf leaf_adv320B0Span5p10_0_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p10_0_14)
          (.leaf leaf_adv320B0Span5p10_0_15))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p10_0_16)
          (.leaf leaf_adv320B0Span5p10_0_17)))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p10_0_18)
        (.split 1 false
          (.leaf leaf_adv320B0Span5p10_0_19)
          (.leaf leaf_adv320B0Span5p10_0_20))))

private theorem support_adv320B0Span5p10_0 : ∀ j, ((model_adv320B0Span5p10_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_0_0_valid : leaf_adv320B0Span5p10_0_0.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p10_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_1_valid : leaf_adv320B0Span5p10_0_1.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p10_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_2_valid : leaf_adv320B0Span5p10_0_2.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p10_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_3_valid : leaf_adv320B0Span5p10_0_3.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p10_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_4_valid : leaf_adv320B0Span5p10_0_4.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p10_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_5_valid : leaf_adv320B0Span5p10_0_5.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p10_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_6_valid : leaf_adv320B0Span5p10_0_6.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p10_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_7_valid : leaf_adv320B0Span5p10_0_7.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p10_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_8_valid : leaf_adv320B0Span5p10_0_8.Valid model_adv320B0Span5p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p10_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_9_valid : leaf_adv320B0Span5p10_0_9.Valid model_adv320B0Span5p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p10_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_10_valid : leaf_adv320B0Span5p10_0_10.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p10_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_11_valid : leaf_adv320B0Span5p10_0_11.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p10_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_12_valid : leaf_adv320B0Span5p10_0_12.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p10_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_13_valid : leaf_adv320B0Span5p10_0_13.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p10_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_14_valid : leaf_adv320B0Span5p10_0_14.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p10_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_15_valid : leaf_adv320B0Span5p10_0_15.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p10_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_16_valid : leaf_adv320B0Span5p10_0_16.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p10_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_17_valid : leaf_adv320B0Span5p10_0_17.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p10_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_18_valid : leaf_adv320B0Span5p10_0_18.Valid model_adv320B0Span5p10_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p10_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_19_valid : leaf_adv320B0Span5p10_0_19.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p10_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_0_20_valid : leaf_adv320B0Span5p10_0_20.Valid model_adv320B0Span5p10_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p10_0_20 (by decide +kernel)

private theorem valid_adv320B0Span5p10_0 : tree_adv320B0Span5p10_0.Valid model_adv320B0Span5p10_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p10_0_0_valid,leaf_adv320B0Span5p10_0_1_valid⟩,⟨leaf_adv320B0Span5p10_0_2_valid,⟨⟨⟨leaf_adv320B0Span5p10_0_3_valid,leaf_adv320B0Span5p10_0_4_valid⟩,⟨leaf_adv320B0Span5p10_0_5_valid,leaf_adv320B0Span5p10_0_6_valid⟩⟩,⟨⟨leaf_adv320B0Span5p10_0_7_valid,leaf_adv320B0Span5p10_0_8_valid⟩,leaf_adv320B0Span5p10_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B0Span5p10_0_10_valid,leaf_adv320B0Span5p10_0_11_valid⟩,⟨leaf_adv320B0Span5p10_0_12_valid,leaf_adv320B0Span5p10_0_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p10_0_14_valid,leaf_adv320B0Span5p10_0_15_valid⟩,⟨leaf_adv320B0Span5p10_0_16_valid,leaf_adv320B0Span5p10_0_17_valid⟩⟩,⟨leaf_adv320B0Span5p10_0_18_valid,⟨leaf_adv320B0Span5p10_0_19_valid,leaf_adv320B0Span5p10_0_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p10_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_0.orders model_adv320B0Span5p10_0.signs := by
    simpa only [model_adv320B0Span5p10_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_0.orders model_adv320B0Span5p10_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_0.orders model_adv320B0Span5p10_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p10_0_0_valid
    · exact cap_adv320B0Span5p10_0_1_valid
    · exact cap_adv320B0Span5p10_0_2_valid
    · exact cap_adv320B0Span5p10_0_3_valid
    · exact cap_adv320B0Span5p10_0_4_valid
    · exact cap_adv320B0Span5p10_0_5_valid
    · exact cap_adv320B0Span5p10_0_6_valid
    · exact cap_adv320B0Span5p10_0_7_valid
    · exact cap_adv320B0Span5p10_0_8_valid
    · exact cap_adv320B0Span5p10_0_9_valid
    · exact cap_adv320B0Span5p10_0_10_valid
    · exact cap_adv320B0Span5p10_0_11_valid
  have hExtra : model_adv320B0Span5p10_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_0.extra.bound := by
    simp only [model_adv320B0Span5p10_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_0.signs i (model_adv320B0Span5p10_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_0 valid_adv320B0Span5p10_0
private def cap_adv320B0Span5p10_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_1_0_valid : cap_adv320B0Span5p10_1_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_1_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_1_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_1_1_valid : cap_adv320B0Span5p10_1_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_1_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p10_1 : ChartReplay 64 13 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 302295684059789467363106622812397043315481699535129811404829913814296650150334279976259719002662388510319665840220292006404754554154972922148830420986010778218237113457031448396905170619672707355199887926433334941712325781774036385768685475810705031214027668900469115443610440681579447572851077439232722845980405653374610683727876593067 j.val
  caps := ![cap_adv320B0Span5p10_1_0,cap_adv320B0Span5p10_1_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_1_0 : ReplayLeaf 13 2 := (decodeReplayLeaf 16 206840375845287205463754665431021537886176607845155269235644195121895396817829917390694822834076618718272705522753080976458959801360218068760554287082735576169276544559155675491496141082032699778754870847495367207695097512307942985434287068349184 (-24791283298872924303/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_1_1 : ReplayLeaf 13 2 := (decodeReplayLeaf 16 311176725149480304645320543026661410186226940923118438623622752546288958231429377215076152057296669524571425070930365712343909789961351096213688406431951010362225743178895160068786438690191267971974980954124322360657986650843280668211755507974656 (-494603252925425511/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_1_2 : ReplayLeaf 13 2 := (decodeReplayLeaf 13 6241593920689418771154090508116729776691127099362458621926534055637092321955108691445038552326991881013260264853206990722163770186937320175552450466255252175538560734486243386279601045652158918128129 (-49717289720657119839/12500000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_1 : ChartTree 13 2 :=
  .split 2 false
    (.leaf leaf_adv320B0Span5p10_1_0)
    (.split 1 false
      (.leaf leaf_adv320B0Span5p10_1_1)
      (.leaf leaf_adv320B0Span5p10_1_2))

private theorem support_adv320B0Span5p10_1 : ∀ j, ((model_adv320B0Span5p10_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_1_0_valid : leaf_adv320B0Span5p10_1_0.Valid model_adv320B0Span5p10_1 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B0Span5p10_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_1_1_valid : leaf_adv320B0Span5p10_1_1.Valid model_adv320B0Span5p10_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p10_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_1_2_valid : leaf_adv320B0Span5p10_1_2.Valid model_adv320B0Span5p10_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span5p10_1_2 (by decide +kernel)

private theorem valid_adv320B0Span5p10_1 : tree_adv320B0Span5p10_1.Valid model_adv320B0Span5p10_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p10_1_0_valid,⟨leaf_adv320B0Span5p10_1_1_valid,leaf_adv320B0Span5p10_1_2_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p10_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_1.orders model_adv320B0Span5p10_1.signs := by
    simpa only [model_adv320B0Span5p10_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_1.orders model_adv320B0Span5p10_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_1.orders model_adv320B0Span5p10_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p10_1_0_valid
    · exact cap_adv320B0Span5p10_1_1_valid
  have hExtra : model_adv320B0Span5p10_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_1.extra.bound := by
    simp only [model_adv320B0Span5p10_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_1.signs i (model_adv320B0Span5p10_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_1 valid_adv320B0Span5p10_1
private def model_adv320B0Span5p10_2 : ChartReplay 64 34 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 4911025138479480064663632699842200084425259777336841410612475730542752888905117132315665238672604372506996573443820939614834714972009738257650835287443152320508156870684916614704026801024874698535525553437806764255885268994825634207167281274129212319732553268984444595830020947792719654875466617222017480121077072503263197007912652458385242565982168124337834862990261437605242953405200906505766200126274624741259976745822557061318181665906716232737269359006579181078677481868294466935201661724994103499290229028616545309606747880922176114641843943324309553936395989393177002556823303890321950777486344592556808597406035113617704432133105058611509162432236755091617433674821444821349919654381273827059657965944937979692042880900571804918246278596164077348671503710156822187865838578615204583074244232727700848644176882219144995469073880418393301914654351713749934870090349306693548 j.val
  caps := ![cap_adv320B0Span5p10_0_0,cap_adv320B0Span5p10_0_2,cap_adv320B0Span5p10_0_11,cap_adv320B0Span5p10_1_0,cap_adv320B0Span5p10_0_9,cap_adv320B0Span5p10_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_2_0 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 880403055533557010578856558114186182402791819846730083320784085101990681930255813952720951157381544781078769303284434993132189778408835625178502297884783154387041543400657637282770884166669723455010290200437912958141224188064944847162437148541440 (-246147809732723028303/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_2_1 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1059906993850074038651412134542921606835232868582320282868822039748766925734313009693713680415844149214136364909470193484129151864018255240026547574534916755323356889755942765243547383470958236947762472922375423075255955330853661403449875329909249 (-198410376766997769/50000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_2_2 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 672528252574085502667999398095197849073776889409184196937102110599771462057558969872170177019770618027298971098762719765053910327362040084979709674689847965232270065257866509213310368713595438185779389264723052127105005522410158579265533903892994 (-247625427278813430459/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_2_3 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 757274522460036643846349761049245296893651882433199536137624790664981633175551676208798186545366455545470910795419250514031675718319710683629431491636351992848994642920628249364201195115170554907367654819400808176974389196504812522830478964560005 (-964238419415435529327/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_2_4 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1207363543159573403584496003259595407206745753859330919170321418668482632197402098376551757045996214877209733331888827774004380603615215045711820680444044709371935490503377498055597667727195802034367923702215163860127091240284503839824533186568709 (-6159599058515138541/1562500000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_2_5 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 24277069156784199373050965447581342860224292561899075294279557016215405516510953155686947649523606318691922678708525035476934416768486444287420846900810953065101728935419286321932391789846862603222465640580636284274264391512029850365549239017989 (-61402755357777887877/15625000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_2 : ChartTree 34 6 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv320B0Span5p10_2_0)
      (.leaf leaf_adv320B0Span5p10_2_1))
    (.split 2 false
      (.leaf leaf_adv320B0Span5p10_2_2)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p10_2_3)
        (.split 2 true
          (.leaf leaf_adv320B0Span5p10_2_4)
          (.leaf leaf_adv320B0Span5p10_2_5))))

private theorem support_adv320B0Span5p10_2 : ∀ j, ((model_adv320B0Span5p10_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_2_0_valid : leaf_adv320B0Span5p10_2_0.Valid model_adv320B0Span5p10_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p10_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_2_1_valid : leaf_adv320B0Span5p10_2_1.Valid model_adv320B0Span5p10_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p10_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_2_2_valid : leaf_adv320B0Span5p10_2_2.Valid model_adv320B0Span5p10_2 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false) leaf_adv320B0Span5p10_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_2_3_valid : leaf_adv320B0Span5p10_2_3.Valid model_adv320B0Span5p10_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p10_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_2_4_valid : leaf_adv320B0Span5p10_2_4.Valid model_adv320B0Span5p10_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B0Span5p10_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_2_5_valid : leaf_adv320B0Span5p10_2_5.Valid model_adv320B0Span5p10_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p10_2_5 (by decide +kernel)

private theorem valid_adv320B0Span5p10_2 : tree_adv320B0Span5p10_2.Valid model_adv320B0Span5p10_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p10_2_0_valid,leaf_adv320B0Span5p10_2_1_valid⟩,⟨leaf_adv320B0Span5p10_2_2_valid,⟨leaf_adv320B0Span5p10_2_3_valid,⟨leaf_adv320B0Span5p10_2_4_valid,leaf_adv320B0Span5p10_2_5_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p10_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_2.orders model_adv320B0Span5p10_2.signs := by
    simpa only [model_adv320B0Span5p10_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_2.orders model_adv320B0Span5p10_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_2.orders model_adv320B0Span5p10_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p10_0_0_valid
    · exact cap_adv320B0Span5p10_0_2_valid
    · exact cap_adv320B0Span5p10_0_11_valid
    · exact cap_adv320B0Span5p10_1_0_valid
    · exact cap_adv320B0Span5p10_0_9_valid
    · exact cap_adv320B0Span5p10_0_10_valid
  have hExtra : model_adv320B0Span5p10_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_2.extra.bound := by
    simp only [model_adv320B0Span5p10_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_2.signs i (model_adv320B0Span5p10_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_2 valid_adv320B0Span5p10_2
private def cap_adv320B0Span5p10_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_3_3_valid : cap_adv320B0Span5p10_3_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_3_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p10_3_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p10_3_5_valid : cap_adv320B0Span5p10_3_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p10_3_5) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p10_3 : ChartReplay 64 62 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 563764198169340988257825322486450097214665258606955968416244494740914269735647409112440627148506996147614525376176007177127068871027067103739681468626546078548572745210057602904119588571712360223325526481284149300429113387449223053145274105149252195152249465961052091392684883396086610018162223134611189486942636128108733854719515625024128488802226005316814281376079250801040878699811467942595901342907380499860193446996944870678526276162267609505794697799894066010841516532829616138319345534454749920804083445826023191934688265508162021307217494258827746908466848436448803152981378527262978885035171417656318534733862556589668679877617664559894209484389252935218880789793841781295156805887786514255405546555992871165812975831725502310947214279712249868863332397931180020402373270247861264730478038144436207743035080265783981842344415802051827545078475980114332983685376043898477492148860845513706950768282464551097341035185367180987424045763165035918371066494113360061519627654010868718638569471216223183427563291170216220371643218419946219421182044994200918046083030704398800915227787301614387327415607501301845763073191959376333845685319786672526922192548337745640341027598515441843295735495595430002168397514360735196061164956821582928323124407149396289822052738970886781111187968291201618544484126157893168157498415789864656922525910020243781464481484493963410899790368662394512442342566717870596258374928892086927154712034602025721737089733239836990952266343546511274262350804951253213450742346522226667113841098496340253102051164399944087214894705968130566282765091044608459386181583209428950091761 j.val
  caps := ![cap_adv320B0Span5p10_1_0,cap_adv320B0Span5p10_0_0,cap_adv320B0Span5p10_0_2,cap_adv320B0Span5p10_3_3,cap_adv320B0Span5p10_0_10,cap_adv320B0Span5p10_3_5,cap_adv320B0Span5p10_1_1,cap_adv320B0Span5p10_0_11,cap_adv320B0Span5p10_0_9,cap_adv320B0Span5p10_0_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_3_0 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 697050735199736767425327703380851488280560755369221275951133094299906703927902650497850367795768008826528694467055045579529617877236558731849146812084940784787819257430172274333843797101822571336201432383702536089336561434316145480004222911807617 (-60504098483606859/15625000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_1 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 1411002828560664972759555738173379542630788422255669088247500758295959682655746819340552969098102541715175631184218294888820345449307807971507994434895756938517313013184128025542308937051667350768046897797366834396529279717467513060909526857482496 (-974375397292067019/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_2 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 844058704257036532178747173493226882024664384571073008835953163525880942162324333415556766100377263109668990321406092114306665250647995215787703693896289990853063849544811544722138146699772132923443379632856707407443637787127451238725795550523521 (-972898679870550919041/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_3 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 72628039968438746618342054019335562850897060759001845066151118002273932531456603003422094277732750529397136689451866641005340512132963261829592379205295244996875766422946299396322686336804031443504375635203322780285888833006317271683349079539841 (-1985821338338652698847/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_4 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 60493998844999713037751831060623232173278696804305890866453476850063096898103687731347745228336781063591258606915878951099508483366996282497495435374049600176667963440511752026538020567259674784998602488293481691293764899372781148046551556370561 (-1984396319603962747437/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_5 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 539187994006719484221736091890141368670083907848733318880469555177720370671657984934693569148859329572331838985153128546099634507388009246011751271666350572821012406003232247816763060901308646751782891099485625008426932937830241368353273985331329 (-122685274170312971193/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_6 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 320656323496142913588802678458865842244194001277542352342169403236382732030545248069354058968245328371140596940502436098771353880771241707686684567084381832613003975687384072645502845001684932656404454242338896587440932812622928030890812840591489 (-246014087468064240231/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_7 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 843159069294156891819284435800570684264843112084104894251452261265191975542890633977909990110739079710638560765616358929958945651303928737694248845733711372640842523909623362824107581915456885191197239184626035282398625949129725606459321689370753 (-99406794190583227803/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_8 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 1195467206331894198023938962605401341446687057946226454384414254349488260402612610724654264340431189965270122275125452465453337388721380748403589653790833978999302330523276832895051701737938890391117285105360396630647342662196107606487611228868870 (-1987343450070329283/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_9 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 1438608564594375832540889600390783009663484404716436973882598967627320963884670396813944920604680730336584783050777333205979866965952873832275728129103351678617634522306446671555553142635633665424087921318238237063788646614996141455968232171831552 (-391150400618808111393/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_10 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 1724162505877405413797682197221769989721276461126288050911637979745703399240186915884247764126323696163821659177727157832633317250239900616508177407596433394025487242181956169571886792327465666266778725146738427720308403045642007481940853252534534 (-1894665657604979699901/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p10_3_11 : ReplayLeaf 62 10 := (decodeReplayLeaf 16 1873246884210331855799593238136561324171169415247793141543290109352810782226924625362893133077843672581675527387729336989286732915719093591761069287323352189952861772737251596904294250316217890918222599929130804180382309119139111114872720244318470 (-952723263233794992453/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_3 : ChartTree 62 10 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv320B0Span5p10_3_0)
        (.leaf leaf_adv320B0Span5p10_3_1))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv320B0Span5p10_3_2)
          (.split 2 true
            (.leaf leaf_adv320B0Span5p10_3_3)
            (.split 0 true
              (.leaf leaf_adv320B0Span5p10_3_4)
              (.split 0 false
                (.leaf leaf_adv320B0Span5p10_3_5)
                (.split 2 false
                  (.leaf leaf_adv320B0Span5p10_3_6)
                  (.leaf leaf_adv320B0Span5p10_3_7))))))
        (.leaf leaf_adv320B0Span5p10_3_8)))
    (.split 0 false
      (.leaf leaf_adv320B0Span5p10_3_9)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p10_3_10)
        (.leaf leaf_adv320B0Span5p10_3_11)))

private theorem support_adv320B0Span5p10_3 : ∀ j, ((model_adv320B0Span5p10_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_3_0_valid : leaf_adv320B0Span5p10_3_0.Valid model_adv320B0Span5p10_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p10_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_1_valid : leaf_adv320B0Span5p10_3_1.Valid model_adv320B0Span5p10_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p10_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_2_valid : leaf_adv320B0Span5p10_3_2.Valid model_adv320B0Span5p10_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span5p10_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_3_valid : leaf_adv320B0Span5p10_3_3.Valid model_adv320B0Span5p10_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p10_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_4_valid : leaf_adv320B0Span5p10_3_4.Valid model_adv320B0Span5p10_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_adv320B0Span5p10_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_5_valid : leaf_adv320B0Span5p10_3_5.Valid model_adv320B0Span5p10_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p10_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_6_valid : leaf_adv320B0Span5p10_3_6.Valid model_adv320B0Span5p10_3 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p10_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_7_valid : leaf_adv320B0Span5p10_3_7.Valid model_adv320B0Span5p10_3 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p10_3_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_8_valid : leaf_adv320B0Span5p10_3_8.Valid model_adv320B0Span5p10_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p10_3_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_9_valid : leaf_adv320B0Span5p10_3_9.Valid model_adv320B0Span5p10_3 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p10_3_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_10_valid : leaf_adv320B0Span5p10_3_10.Valid model_adv320B0Span5p10_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p10_3_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p10_3_11_valid : leaf_adv320B0Span5p10_3_11.Valid model_adv320B0Span5p10_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p10_3_11 (by decide +kernel)

private theorem valid_adv320B0Span5p10_3 : tree_adv320B0Span5p10_3.Valid model_adv320B0Span5p10_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p10_3_0_valid,leaf_adv320B0Span5p10_3_1_valid⟩,⟨⟨leaf_adv320B0Span5p10_3_2_valid,⟨leaf_adv320B0Span5p10_3_3_valid,⟨leaf_adv320B0Span5p10_3_4_valid,⟨leaf_adv320B0Span5p10_3_5_valid,⟨leaf_adv320B0Span5p10_3_6_valid,leaf_adv320B0Span5p10_3_7_valid⟩⟩⟩⟩⟩,leaf_adv320B0Span5p10_3_8_valid⟩⟩,⟨leaf_adv320B0Span5p10_3_9_valid,⟨leaf_adv320B0Span5p10_3_10_valid,leaf_adv320B0Span5p10_3_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p10_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_3.orders model_adv320B0Span5p10_3.signs := by
    simpa only [model_adv320B0Span5p10_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_3.orders model_adv320B0Span5p10_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_3.orders model_adv320B0Span5p10_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p10_1_0_valid
    · exact cap_adv320B0Span5p10_0_0_valid
    · exact cap_adv320B0Span5p10_0_2_valid
    · exact cap_adv320B0Span5p10_3_3_valid
    · exact cap_adv320B0Span5p10_0_10_valid
    · exact cap_adv320B0Span5p10_3_5_valid
    · exact cap_adv320B0Span5p10_1_1_valid
    · exact cap_adv320B0Span5p10_0_11_valid
    · exact cap_adv320B0Span5p10_0_9_valid
    · exact cap_adv320B0Span5p10_0_1_valid
  have hExtra : model_adv320B0Span5p10_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_3.extra.bound := by
    simp only [model_adv320B0Span5p10_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_3.signs i (model_adv320B0Span5p10_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_3 valid_adv320B0Span5p10_3

private def model_adv320B0Span5p10_4 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 79921029202318797346997113300319054480159760150243334972929724327627314747833063885682849064753329173995693493843422239499042428525866520981423267275166382 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_4_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 1407457554683814714054520947980297844496881798574946071830856931207339205143215927207073561989308177377691007872028879632320832793851144792127527134300798068001723011065358887695320247319865428455276352987738348026909600676975559415699661561118720 (-994343976849423024207/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_4 : ChartTree 6 0 :=
  .leaf leaf_adv320B0Span5p10_4_0

private theorem support_adv320B0Span5p10_4 : ∀ j, ((model_adv320B0Span5p10_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_4_0_valid : leaf_adv320B0Span5p10_4_0.Valid model_adv320B0Span5p10_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p10_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p10_4 : tree_adv320B0Span5p10_4.Valid model_adv320B0Span5p10_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p10_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p10_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_4.orders model_adv320B0Span5p10_4.signs := by
    simpa only [model_adv320B0Span5p10_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_4.orders model_adv320B0Span5p10_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_4.orders model_adv320B0Span5p10_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p10_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_4.extra.bound := by
    simp only [model_adv320B0Span5p10_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_4.signs i (model_adv320B0Span5p10_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_4 valid_adv320B0Span5p10_4

private def model_adv320B0Span5p10_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 172544475652690033289958903137079516999374443508816369549272324501485386766796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p10_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 839121247944940767610585183708662161610160005871748148563365802426087170224641544340679271277736885966071474521833330607673846573841101444298138142348910572546407672478654446864600607517929439828512902326539609977073919289664920969427475913011200 (-975284864622847910433/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p10_5 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p10_5_0

private theorem support_adv320B0Span5p10_5 : ∀ j, ((model_adv320B0Span5p10_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p10_5_0_valid : leaf_adv320B0Span5p10_5_0.Valid model_adv320B0Span5p10_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p10_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p10_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p10_5 : tree_adv320B0Span5p10_5.Valid model_adv320B0Span5p10_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p10_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p10_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p10_5.orders model_adv320B0Span5p10_5.signs := by
    simpa only [model_adv320B0Span5p10_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p10_5.orders model_adv320B0Span5p10_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p10_5.orders model_adv320B0Span5p10_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p10_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p10_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p10_5.extra.bound := by
    simp only [model_adv320B0Span5p10_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p10_5.signs i (model_adv320B0Span5p10_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p10_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p10_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p10_5 valid_adv320B0Span5p10_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p10_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p10_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p10_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p10_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p10_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p10_5 p ha hb X h

#print axioms solution
