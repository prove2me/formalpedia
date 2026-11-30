-- Prove2me | solution 1 for Hlawka320.advB0Span5p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:41:44.914716+00:00
-- url     : https://prove2.me/submissions/0c916eaa-5246-48d0-b9c3-8f43a4db1619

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
private def cap_adv320B0Span5p14_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_0_valid : cap_adv320B0Span5p14_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_1_valid : cap_adv320B0Span5p14_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_2_valid : cap_adv320B0Span5p14_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_3_valid : cap_adv320B0Span5p14_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_4_valid : cap_adv320B0Span5p14_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(35100805953/40000000000:ℚ),(31057257/100000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_5_valid : cap_adv320B0Span5p14_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_6_valid : cap_adv320B0Span5p14_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(5262677/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_7_valid : cap_adv320B0Span5p14_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_8_valid : cap_adv320B0Span5p14_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_9_valid : cap_adv320B0Span5p14_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_10_valid : cap_adv320B0Span5p14_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_11_valid : cap_adv320B0Span5p14_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_12_valid : cap_adv320B0Span5p14_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_13_valid : cap_adv320B0Span5p14_0_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_13) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_14_valid : cap_adv320B0Span5p14_0_14.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_14) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p14_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p14_0_15_valid : cap_adv320B0Span5p14_0_15.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p14_0_15) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p14_0 : ChartReplay 64 80 16 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 3480242853876304817033267146479717240029813490088290223166240935820693962930786967420904324167862227696677760692191992507173973448518338037191590880126579043797644731639449805739750004251939368044785660175228439961858448111055482443378558993628031249481346859087939519873668165180081921993246838160796233406929137901991395937088332420847830578982573704015577868785448616207789011117081368709599600022082848123671702692324444895515796931164414888827839518980409552852510822021672099596912793228568615707767098782086213876114745810884383157483089577720029849451800290567734642843622663205172400192573490156116071567614798537632531977311146610678693289753978032055781060835116808687795657955036561056839778866506070881748386084682841719272155719116703172863138970520964130950684157036448830113433177891572013317934941148380300659129521843462222743629403020337051495893956304856753150098523689012155498416500244644887897174201252921637025679914009361884664275625100370459131556555020479025177003915180965904170181245952486375877025538301389347936448693997803406420109838535709503662411271022554996292105462226495800723736693002269918048324517766780440973113025676942146306168067322426877532697913303493685438002791455265418683072715310007326619591299264199861175755129309188187765266684936791163146517700369375434720651950484961624839782480539143325409930295405657046223632520363423109683643110263998964499571442460396408873289416701562526783467747379211606379487710471220588294387242235972380143300744573914775116186290427620053019466605480008822209358076539234421149612256968137547573193259997472031412199724417361901620037225161909509491352455889951972562670887006541891668803143772460627362480784261356628958778665188079885256978569566178189653902735205754125324480279598344059621910543709031409054225806648384830411447668114751728719673695879493583000400617840387889247890416558557223351003066702184892525040399241429182610618912087608375539664869164884086165432091520276057165338558109793201538349478679137002690392233131920697658813568357810305549109246635377822232004 j.val
  caps := ![cap_adv320B0Span5p14_0_0,cap_adv320B0Span5p14_0_1,cap_adv320B0Span5p14_0_2,cap_adv320B0Span5p14_0_3,cap_adv320B0Span5p14_0_4,cap_adv320B0Span5p14_0_5,cap_adv320B0Span5p14_0_6,cap_adv320B0Span5p14_0_7,cap_adv320B0Span5p14_0_8,cap_adv320B0Span5p14_0_9,cap_adv320B0Span5p14_0_10,cap_adv320B0Span5p14_0_11,cap_adv320B0Span5p14_0_12,cap_adv320B0Span5p14_0_13,cap_adv320B0Span5p14_0_14,cap_adv320B0Span5p14_0_15]
  extra := asRow 0 0

private def leaf_adv320B0Span5p14_0_0 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 170766157294093374907077345323968627760181329868449469845286941825895092651173109365413163875976288891904447169421311393123490676381894223069765606471695252374437331658728614219570766483060596327013619368599203386106362685023715248681210083643522 (-1988307674274352859691/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_1 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3013621782467280388522856930794325361188709661834587789765207299794717337865986778201860651392889695347170624181243024755906579647412403465339288217374514871441638271671545171220069243052428724412891619604668833611423313926350784857187702688469250 (-1970588802990523127757/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_2 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3307858728794626309166159965526656449505991693461941691128629114001912100625285199172568677066208562549997903410656474861661979013890692019838838223512233636771819266147024393336136483736133570674880457132926443084790209128891738735760243171549314 (-989621443104237496161/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_3 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3269654001491332935032657957009145314367492934861365954612856797053520061903182398486259930165840780678581104566240806998609391114463027072037199252773718237362132173108172764483004453911440352904658477876945130693517050567732345960013431021559938 (-246780965815119117/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_4 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 160679795680970228540731775401923620398622526555060234052629058826608011324615936899484027934011879296047443691147356398798186890829515540884854257864988848473741889651808316252552991823176816268121615571296665505303036522996681404393356277977218 (-1973722885190531373393/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_5 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3206420621544911305517163067760679811371073510294388846501025098597392948546446909651171373168884669568758826919061208896352431101487066155126050404525376775522395680207988311239615335285964338690929963779626424466225547349275535786346905484677250 (-491999549311102761/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_6 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3176334618564551763884523512581700322106720438921032012656397975308782009340926137169383724388874636052426197275588948528139645840836249332945476828952468804483111663937896457387602727721434155785930345824957535007525298991007924588721160053690498 (-245309057793639663/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_7 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 100391620406303330639198877630559694161979194344876324167020428740096244672856240206026867090986899219326195190721591385224263166456444257303105825595654924572436027746561056296831802221282784925257339498560226328533781865685731168498132775067778 (-39513902045256574767/10000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_8 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 242472838440304016858639623800210531496895742233237690191298040820842260018138024442833656327017149649221854020852345917288868962144416799082711325898362721051036292979124004020127621413335032054316474534792516356623587609709443711109087407607938 (-243448006310704558071/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_9 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 175145297632093503208083396905235568605472449387344136320165732691603699872798165273785336794377059871362011345462144318230279292524648167448049894330653743547425858299751017580683106290650823129646248081695090843553548911680406720654481803747458 (-488856372241754344281/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_10 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 2985512689484681482532260209827424923237221094895994053418406962339064562737717565706666564663310530591295740838402857041302744439255989048633470770138106595455439601846116928673694533658233944625101540968206436247542393679545892072160460998603019 (-494909414028722281881/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_11 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 1315906393740590877163458021995974435709130038103307226897350077156158106867325961031901636946895696877027485996086287201307931481335796958289733104692135681577111395856267949894783543733278278861903430789062624317092058089223402764227600319336715 (-988987196018070371571/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_12 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 2203030025695967596077219100819371173941818745666557691724462313865943749354986970837151219948021768271679825906147939761386768413766219610865643095494540966798590926137730679882126235102384959952178923887380257508964537969337750352070235659808898 (-1968185790746944053447/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_13 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3396563481076815022353565107065199259604032348737606113930532204355469850609914956522957664444598383220916437470218363693788252834617482331767606729457313583428480398770872406394565921541105409460053810549941718695336578860935583672606955220091010 (-122251573149659289477/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_14 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 3241532770638711843255431709252239962275783307098003043908634439234712189730156079678297338073405748330018110645981108451067920040549470094137882747941138015869312783633622869836605877750560327506886099574016731511930259734009795204769290488455298 (-991273439737313755161/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_15 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 514443461291066073619555370301775433961224673080623612702017179526154033996458554746818941982762896882792002606999450023893072132410096773333148621921392214861197129179931242197652145109138916229828582555525809507819811012683491894403406628884610 (-497194725938391399537/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_16 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 1077414204353708140965519855677858979157957102588737454206103245937877748638416942573904504094511972047755581760692758400117411632827598435740982655922313891187889196162751571671678232188740940368934335715327793043735433303951319433075135837409410 (-496172396294316631869/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_17 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 560678535679125438035048085995373701030514299971472104085986416124300600401449895356893044572416512682306859027184718506409812168472871006412297058142410851275302404629791109073313300702623510457116942096638636260312194356504169552169108541108354 (-124311275774353972377/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_0_18 : ReplayLeaf 80 16 := (decodeReplayLeaf 16 1280873661740563380689645729033879922736505482641827481682391187818763927882223640740083964319870450492562333672751934842793809995422310637682967089488020948314451916518805154313013742419677358253163134148589748112550881808919424672202571009015938 (-247499270582114856843/62500000000000000000:ℚ) true)

private def tree_adv320B0Span5p14_0 : ChartTree 80 16 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 0 true
            (.leaf leaf_adv320B0Span5p14_0_0)
            (.leaf leaf_adv320B0Span5p14_0_1))
          (.leaf leaf_adv320B0Span5p14_0_2))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p14_0_3)
          (.split 0 true
            (.split 1 false
              (.split 0 false
                (.leaf leaf_adv320B0Span5p14_0_4)
                (.leaf leaf_adv320B0Span5p14_0_5))
              (.split 2 false
                (.split 2 true
                  (.split 0 false
                    (.leaf leaf_adv320B0Span5p14_0_6)
                    (.leaf leaf_adv320B0Span5p14_0_7))
                  (.leaf leaf_adv320B0Span5p14_0_8))
                (.leaf leaf_adv320B0Span5p14_0_9)))
            (.split 1 true
              (.split 1 false
                (.leaf leaf_adv320B0Span5p14_0_10)
                (.leaf leaf_adv320B0Span5p14_0_11))
              (.leaf leaf_adv320B0Span5p14_0_12)))))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p14_0_13)
        (.leaf leaf_adv320B0Span5p14_0_14)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv320B0Span5p14_0_15)
        (.split 0 false
          (.leaf leaf_adv320B0Span5p14_0_16)
          (.leaf leaf_adv320B0Span5p14_0_17)))
      (.leaf leaf_adv320B0Span5p14_0_18))

private theorem support_adv320B0Span5p14_0 : ∀ j, ((model_adv320B0Span5p14_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p14_0_0_valid : leaf_adv320B0Span5p14_0_0.Valid model_adv320B0Span5p14_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p14_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_1_valid : leaf_adv320B0Span5p14_0_1.Valid model_adv320B0Span5p14_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p14_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_2_valid : leaf_adv320B0Span5p14_0_2.Valid model_adv320B0Span5p14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p14_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_3_valid : leaf_adv320B0Span5p14_0_3.Valid model_adv320B0Span5p14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p14_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_4_valid : leaf_adv320B0Span5p14_0_4.Valid model_adv320B0Span5p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p14_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_5_valid : leaf_adv320B0Span5p14_0_5.Valid model_adv320B0Span5p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p14_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_6_valid : leaf_adv320B0Span5p14_0_6.Valid model_adv320B0Span5p14_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p14_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_7_valid : leaf_adv320B0Span5p14_0_7.Valid model_adv320B0Span5p14_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span5p14_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_8_valid : leaf_adv320B0Span5p14_0_8.Valid model_adv320B0Span5p14_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p14_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_9_valid : leaf_adv320B0Span5p14_0_9.Valid model_adv320B0Span5p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p14_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_10_valid : leaf_adv320B0Span5p14_0_10.Valid model_adv320B0Span5p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p14_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_11_valid : leaf_adv320B0Span5p14_0_11.Valid model_adv320B0Span5p14_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p14_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_12_valid : leaf_adv320B0Span5p14_0_12.Valid model_adv320B0Span5p14_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p14_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_13_valid : leaf_adv320B0Span5p14_0_13.Valid model_adv320B0Span5p14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p14_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_14_valid : leaf_adv320B0Span5p14_0_14.Valid model_adv320B0Span5p14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span5p14_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_15_valid : leaf_adv320B0Span5p14_0_15.Valid model_adv320B0Span5p14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p14_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_16_valid : leaf_adv320B0Span5p14_0_16.Valid model_adv320B0Span5p14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p14_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_17_valid : leaf_adv320B0Span5p14_0_17.Valid model_adv320B0Span5p14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p14_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_0_18_valid : leaf_adv320B0Span5p14_0_18.Valid model_adv320B0Span5p14_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p14_0_18 (by decide +kernel)

private theorem valid_adv320B0Span5p14_0 : tree_adv320B0Span5p14_0.Valid model_adv320B0Span5p14_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p14_0_0_valid,leaf_adv320B0Span5p14_0_1_valid⟩,leaf_adv320B0Span5p14_0_2_valid⟩,⟨leaf_adv320B0Span5p14_0_3_valid,⟨⟨⟨leaf_adv320B0Span5p14_0_4_valid,leaf_adv320B0Span5p14_0_5_valid⟩,⟨⟨⟨leaf_adv320B0Span5p14_0_6_valid,leaf_adv320B0Span5p14_0_7_valid⟩,leaf_adv320B0Span5p14_0_8_valid⟩,leaf_adv320B0Span5p14_0_9_valid⟩⟩,⟨⟨leaf_adv320B0Span5p14_0_10_valid,leaf_adv320B0Span5p14_0_11_valid⟩,leaf_adv320B0Span5p14_0_12_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p14_0_13_valid,leaf_adv320B0Span5p14_0_14_valid⟩⟩,⟨⟨leaf_adv320B0Span5p14_0_15_valid,⟨leaf_adv320B0Span5p14_0_16_valid,leaf_adv320B0Span5p14_0_17_valid⟩⟩,leaf_adv320B0Span5p14_0_18_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p14_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p14_0.orders model_adv320B0Span5p14_0.signs := by
    simpa only [model_adv320B0Span5p14_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p14_0.orders model_adv320B0Span5p14_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p14_0.orders model_adv320B0Span5p14_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p14_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p14_0_0_valid
    · exact cap_adv320B0Span5p14_0_1_valid
    · exact cap_adv320B0Span5p14_0_2_valid
    · exact cap_adv320B0Span5p14_0_3_valid
    · exact cap_adv320B0Span5p14_0_4_valid
    · exact cap_adv320B0Span5p14_0_5_valid
    · exact cap_adv320B0Span5p14_0_6_valid
    · exact cap_adv320B0Span5p14_0_7_valid
    · exact cap_adv320B0Span5p14_0_8_valid
    · exact cap_adv320B0Span5p14_0_9_valid
    · exact cap_adv320B0Span5p14_0_10_valid
    · exact cap_adv320B0Span5p14_0_11_valid
    · exact cap_adv320B0Span5p14_0_12_valid
    · exact cap_adv320B0Span5p14_0_13_valid
    · exact cap_adv320B0Span5p14_0_14_valid
    · exact cap_adv320B0Span5p14_0_15_valid
  have hExtra : model_adv320B0Span5p14_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p14_0.extra.bound := by
    simp only [model_adv320B0Span5p14_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p14_0.signs i (model_adv320B0Span5p14_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p14_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p14_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p14_0 valid_adv320B0Span5p14_0
private def model_adv320B0Span5p14_1 : ChartReplay 64 72 13 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 4338718601418052045365482309928317417779509122210474602219558614896739254070199615984790316143535874033412138589517959882030080391250636955822484045230650684373095775015106470737836028208101875008579429873822939097276735091166950576521384713202615097748458639016419272086043877920495321795537862757019641879217190398808312926464947067303072441267682907607247483835735138690580122587744096762452357990939044479126597708748455346620361857618252451446193906563298881273053971514723683517353357483916701016173008972958864744577694569332159288575533038762076036784524829876149359182220633303815461718101403047103961937078635113859780772886182674316622805817492107406049884177565054653512762195826080995624264645551878247012327583507669654289292786323434818354612494662137729065616601129484306294981055598293435413477938706520597106627340683917497117684116031255049349940470938834031466549509133145372496251484140569910641284455572511089457736524663149468227551111284704112280860063308429914329992326879832892568783206425548228166997450921547276910185924362362517122157226894011873692455837330390260148390266933361766184580593344395177301232516342424624691731463632718950693582637388865311623850298309313627903854730768102848198879326908161035498801915433221600650929916153455590070035531825131546873669857604352115486823685447293971293995577371890549686469469494489131418425733588052012547603826791520774258541245437604945608803437796197198732736523031421491156539968168512870045191812717083515147117827309172069576730269433843253020332065624151202265425749298685923391634907598923907960528353935114351933792005842096142578279819344510503290138574539513685924165223478856143764908182209987664344532570641981184147625373922994934643897914596600339331997839956348124286587569226395304919485882017152291220204582252110292057101467427547598642533049876401866957254154417581 j.val
  caps := ![cap_adv320B0Span5p14_0_0,cap_adv320B0Span5p14_0_1,cap_adv320B0Span5p14_0_2,cap_adv320B0Span5p14_0_3,cap_adv320B0Span5p14_0_4,cap_adv320B0Span5p14_0_8,cap_adv320B0Span5p14_0_6,cap_adv320B0Span5p14_0_11,cap_adv320B0Span5p14_0_12,cap_adv320B0Span5p14_0_13,cap_adv320B0Span5p14_0_9,cap_adv320B0Span5p14_0_14,cap_adv320B0Span5p14_0_15]
  extra := asRow 0 0

private def leaf_adv320B0Span5p14_1_0 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 182258636450750745800460402652580864322174823393952701338902619527527785426118254742807047520328421663974071858907431281814904437769067199972637810994103953702779644432288871734882845599915940586599024726752406827160641026149660765661809370136832 (-993437069068323250893/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_1 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2981405062359370516860182663068599029291356197455457068853181613556171804204628084567545699010006780165399742750989160732300118014789266562785466043226166980896292699276342466996880796839197011878425736329313036500444365169676410160387845326020866 (-246321781000129678689/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_2 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3339833629191618942806790495092985021968800433194252118377199226252679025549650448106883721005977385808474529634796702294897716339732980061646214731897576876151214063508772330314475435532127995618898349003613921665218079209108593811586996440301698 (-396499268128900135773/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_3 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3302751811146981531571906950129440083216642933461391766665002935488103244898114239123088534750153352300103106665622557840448473550152063570690531573368171407286059026248094382917592988949092315698557785148580819333307503261769291380104228405707009 (-989697599296782357/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_4 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3054229938269655683216317168144248584959554874937495184433983042026186817148362592744649484745296653247159577624496386800776330876110777474501627240240973471867979501588028518117936097465847305099230567056842643889311214586077774078982750477156612 (-248023180132344627/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_5 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3076765795392142278859090749491926413561084130693523237227105266547406296220709669462556699805105237320456459058255508320406992906809591127633848574678343176585767381824366735928019408418261024174778505434234432796006978701777527412110867187847298 (-993885659010692181/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_6 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2932655781873076055068465984113620454822309245092382260293821484347333083522066198464026028370208619622666043562106461254917510803000412267652431968233856400751033463815323879150469364229802770316862348690511823461881549055746050946638765064077575 (-7730975216535782931/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_7 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2872269175244730271912374181974335076562236316341805404598366855479992858430076240345478170755302666140127650703234116758779809298851738660308123735728600227127664316412587996538730052224478233343777353963457532813763928934004954157181758467879042 (-493561916859964429347/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_8 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2250567446652948786534747794014056419771277683887639945849821528762158487660789616593145163412431037595538511790175076579412246326252262714235623272227477871186192931838701743147498071701665862196896410373868943469104332475633479327866986182115458 (-396537741464839635747/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_9 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 1300089811411936340733970740982784343664111373210584389913082981705757299410756774784484164508445253206336689360632277052637428016214817034308519443812120478340808422253311570533484645441953218759623611224255826021586148503282510172257055848865922 (-1981964959612594960137/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_10 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 1140622110401241630011699965575164141591592937482652184028954067068824221501970099031385692052676440260009277895510186643931180931582771274134111404320903336436082719858654593102997099096859443401690306730296469672951719467777682583840163094495362 (-1969879410161733736029/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_11 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 558608690230206422104602345121815118165176008123936775689546206968064266820133051164506899241390839800228192231072951923224718256894266362174336101366097257152509645929074058101609478095173073276581937488350566461855660409844917889433164889415810 (-1988741508411093996207/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_12 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2586006210442647401461775859667495345666544156129259936664011033191768749803809838619073664198782644100779484662906218939013907529740790117599083547564271665571813949912383243446140598293776502794583067029257567714949578321712106521245074720854146 (-24427048199719534173/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_13 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 680606682294176549487368338803414233492274733015998972983533137935441000390524542384655510412663746976154362124920132640327213601554519907141147804081544699302611805314008251676046862904340231024183628045622375113178462984538929206410472500011138 (-248476693438312731993/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_14 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3395354356475297175765920517551603367396064030225573046451284586702177283668930471186715537709223240386571329276007467114521437957323824101916937019244449790987065323903533053705476690570550394296384262407312978297283461176462651611932514305572994 (-1955328838571900053143/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_15 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 3180315266899392537923586294701335133365304970035698123129195874638572924065627541450625983143275939639971327122538202190375760394640272783228808030442635028053284567634147359707135711795187975082413523787402853326120931512663763728488608087404674 (-123919984994657101167/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p14_1_16 : ReplayLeaf 72 13 := (decodeReplayLeaf 16 2618931901975747242420452744917678592529814051623532321878316765440064797525373398581598562297440100367537369096304736355597913595260564498422517446046974279826795396304060966939860192543831797507265487574427519024572312129327923610034740088754306 (-1981488594655058826063/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p14_1 : ChartTree 72 13 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 0 true
            (.leaf leaf_adv320B0Span5p14_1_0)
            (.leaf leaf_adv320B0Span5p14_1_1))
          (.leaf leaf_adv320B0Span5p14_1_2))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p14_1_3)
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p14_1_4)
                (.leaf leaf_adv320B0Span5p14_1_5))
              (.split 1 false
                (.leaf leaf_adv320B0Span5p14_1_6)
                (.leaf leaf_adv320B0Span5p14_1_7)))
            (.split 0 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p14_1_8)
                (.leaf leaf_adv320B0Span5p14_1_9))
              (.leaf leaf_adv320B0Span5p14_1_10)))))
      (.split 1 false
        (.leaf leaf_adv320B0Span5p14_1_11)
        (.split 0 false
          (.leaf leaf_adv320B0Span5p14_1_12)
          (.leaf leaf_adv320B0Span5p14_1_13))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv320B0Span5p14_1_14)
        (.leaf leaf_adv320B0Span5p14_1_15))
      (.leaf leaf_adv320B0Span5p14_1_16))

private theorem support_adv320B0Span5p14_1 : ∀ j, ((model_adv320B0Span5p14_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p14_1_0_valid : leaf_adv320B0Span5p14_1_0.Valid model_adv320B0Span5p14_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p14_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_1_valid : leaf_adv320B0Span5p14_1_1.Valid model_adv320B0Span5p14_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p14_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_2_valid : leaf_adv320B0Span5p14_1_2.Valid model_adv320B0Span5p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p14_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_3_valid : leaf_adv320B0Span5p14_1_3.Valid model_adv320B0Span5p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p14_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_4_valid : leaf_adv320B0Span5p14_1_4.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p14_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_5_valid : leaf_adv320B0Span5p14_1_5.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p14_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_6_valid : leaf_adv320B0Span5p14_1_6.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p14_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_7_valid : leaf_adv320B0Span5p14_1_7.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p14_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_8_valid : leaf_adv320B0Span5p14_1_8.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p14_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_9_valid : leaf_adv320B0Span5p14_1_9.Valid model_adv320B0Span5p14_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p14_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_10_valid : leaf_adv320B0Span5p14_1_10.Valid model_adv320B0Span5p14_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p14_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_11_valid : leaf_adv320B0Span5p14_1_11.Valid model_adv320B0Span5p14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p14_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_12_valid : leaf_adv320B0Span5p14_1_12.Valid model_adv320B0Span5p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p14_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_13_valid : leaf_adv320B0Span5p14_1_13.Valid model_adv320B0Span5p14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p14_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_14_valid : leaf_adv320B0Span5p14_1_14.Valid model_adv320B0Span5p14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p14_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_15_valid : leaf_adv320B0Span5p14_1_15.Valid model_adv320B0Span5p14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p14_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p14_1_16_valid : leaf_adv320B0Span5p14_1_16.Valid model_adv320B0Span5p14_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p14_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p14_1_16 (by decide +kernel)

private theorem valid_adv320B0Span5p14_1 : tree_adv320B0Span5p14_1.Valid model_adv320B0Span5p14_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p14_1_0_valid,leaf_adv320B0Span5p14_1_1_valid⟩,leaf_adv320B0Span5p14_1_2_valid⟩,⟨leaf_adv320B0Span5p14_1_3_valid,⟨⟨⟨leaf_adv320B0Span5p14_1_4_valid,leaf_adv320B0Span5p14_1_5_valid⟩,⟨leaf_adv320B0Span5p14_1_6_valid,leaf_adv320B0Span5p14_1_7_valid⟩⟩,⟨⟨leaf_adv320B0Span5p14_1_8_valid,leaf_adv320B0Span5p14_1_9_valid⟩,leaf_adv320B0Span5p14_1_10_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p14_1_11_valid,⟨leaf_adv320B0Span5p14_1_12_valid,leaf_adv320B0Span5p14_1_13_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p14_1_14_valid,leaf_adv320B0Span5p14_1_15_valid⟩,leaf_adv320B0Span5p14_1_16_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p14_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p14_1.orders model_adv320B0Span5p14_1.signs := by
    simpa only [model_adv320B0Span5p14_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p14_1.orders model_adv320B0Span5p14_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p14_1.orders model_adv320B0Span5p14_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p14_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p14_0_0_valid
    · exact cap_adv320B0Span5p14_0_1_valid
    · exact cap_adv320B0Span5p14_0_2_valid
    · exact cap_adv320B0Span5p14_0_3_valid
    · exact cap_adv320B0Span5p14_0_4_valid
    · exact cap_adv320B0Span5p14_0_8_valid
    · exact cap_adv320B0Span5p14_0_6_valid
    · exact cap_adv320B0Span5p14_0_11_valid
    · exact cap_adv320B0Span5p14_0_12_valid
    · exact cap_adv320B0Span5p14_0_13_valid
    · exact cap_adv320B0Span5p14_0_9_valid
    · exact cap_adv320B0Span5p14_0_14_valid
    · exact cap_adv320B0Span5p14_0_15_valid
  have hExtra : model_adv320B0Span5p14_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p14_1.extra.bound := by
    simp only [model_adv320B0Span5p14_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p14_1.signs i (model_adv320B0Span5p14_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p14_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p14_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p14_1 valid_adv320B0Span5p14_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p14_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p14_1 p ha hb X h

#print axioms solution
