-- Prove2me | solution 1 for Hlawka320.advB0Span33p57
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T21:06:57.280907+00:00
-- url     : https://prove2.me/submissions/6066746b-6b6f-4f4a-b481-502187b0efa2

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span33N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113042854953, 10113042854956), (10226475851839, 10226475851842), (10340297320500, 10340297320503),
  (10454505610640, 10454505610643), (10569099091449, 10569099091452), (10684076151220, 10684076151223), (10799435196991, 10799435196994),
  (10915174654182, 10915174654185), (11031292966255, 11031292966258), (11147788594375, 11147788594378), (11264660017081, 11264660017084),
  (11381905729965, 11381905729968), (11499524245365, 11499524245368), (11617514092054, 11617514092057), (11735873814949, 11735873814952),
  (11854601974822, 11854601974825), (11973697148015, 11973697148018), (12093157926166, 12093157926169), (12212982915943, 12212982915946),
  (12333170738780, 12333170738783), (12453720030625, 12453720030628), (12574629441684, 12574629441687), (12695897636186, 12695897636189),
  (12817523292139, 12817523292142), (12939505101102, 12939505101105), (13061841767953, 13061841767956), (13184532010676, 13184532010679),
  (13307574560137, 13307574560140), (13430968159876, 13430968159879), (13554711565900, 13554711565903), (13678803546482, 13678803546485),
  (13803242881960, 13803242881963), (13928028364549, 13928028364552), (14053158798148, 14053158798151), (14178632998160, 14178632998163),
  (14304449791305, 14304449791308), (14430608015449, 14430608015452), (14557106519430, 14557106519433), (14683944162886, 14683944162889),
  (14811119816092, 14811119816095), (14938632359799, 14938632359802), (15066480685071, 15066480685074), (15194663693135, 15194663693138),
  (15323180295226, 15323180295229), (15452029412438, 15452029412441), (15581209975580, 15581209975583), (15710720925030, 15710720925033),
  (15840561210599, 15840561210602), (15970729791391, 15970729791394), (16101225635668, 16101225635671), (16232047720723, 16232047720726),
  (16363195032746, 16363195032749), (16494666566698, 16494666566701), (16626461326191, 16626461326194), (16758578323362, 16758578323365),
  (16891016578756, 16891016578759), (17023775121209, 17023775121212), (17156852987731, 17156852987734), (17290249223398, 17290249223401),
  (17423962881236, 17423962881239), (17557993022120, 17557993022123), (17692338714660, 17692338714663), (17826999035102, 17826999035105),
  (17961973067225, 17961973067228), (18097259902237, 18097259902240), (18232858638681, 18232858638684), (18368768382339, 18368768382342),
  (18504988246130, 18504988246133), (18641517350025, 18641517350028), (18778354820949, 18778354820952), (18915499792697, 18915499792700),
  (19052951405840, 19052951405843), (19190708807643, 19190708807646), (19328771151976, 19328771151979), (19467137599233, 19467137599236),
  (19605807316250, 19605807316253), (19744779476221, 19744779476224), (19884053258622, 19884053258625), (20023627849131, 20023627849134),
  (20163502439554, 20163502439557), (20303676227744, 20303676227747), (20444148417536, 20444148417539), (20584918218663, 20584918218666),
  (20725984846694, 20725984846697), (20867347522960, 20867347522963), (21009005474483, 21009005474486), (21150957933909, 21150957933912),
  (21293204139446, 21293204139449), (21435743334788, 21435743334791), (21578574769061, 21578574769064), (21721697696751, 21721697696754),
  (21865111377648, 21865111377651), (22008815076778, 22008815076781), (22152808064349, 22152808064352), (22297089615684, 22297089615687),
  (22441659011168, 22441659011171), (22586515536189, 22586515536192), (22731658481081, 22731658481084), (22877087141064, 22877087141067),
  (23022800816196, 23022800816199), (23168798811314, 23168798811317), (23315080435982, 23315080435985), (23461645004436, 23461645004439),
  (23608491835537, 23608491835540), (23755620252718, 23755620252721), (23903029583930, 23903029583933), (24050719161599, 24050719161602),
  (24198688322572, 24198688322575), (24346936408073, 24346936408076), (24495462763653, 24495462763656), (24644266739144, 24644266739147),
  (24793347688615, 24793347688618), (24942704970325, 24942704970328), (25092337946677, 25092337946680), (25242245984180, 25242245984183),
  (25392428453399, 25392428453402), (25542884728918, 25542884728921), (25693614189292, 25693614189295), (25844616217012, 25844616217015),
  (25995890198462, 25995890198465), (26147435523876, 26147435523879), (26299251587302, 26299251587305), (26451337786561, 26451337786564),
  (26603693523212, 26603693523215), (26756318202507, 26756318202510), (26909211233362, 26909211233365), (27062372028313, 27062372028316),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span33N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B0Span33N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span33N128 : supportGridAdverse375BLower320B0Span33N128.Valid (13/9:ℚ) (13/9:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_adv320B0Span33p57_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_0_valid : cap_adv320B0Span33p57_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_1_valid : cap_adv320B0Span33p57_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_2_valid : cap_adv320B0Span33p57_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_3_valid : cap_adv320B0Span33p57_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_4_valid : cap_adv320B0Span33p57_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_5_valid : cap_adv320B0Span33p57_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_6_valid : cap_adv320B0Span33p57_0_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_7_valid : cap_adv320B0Span33p57_0_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_8_valid : cap_adv320B0Span33p57_0_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_8) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_9_valid : cap_adv320B0Span33p57_0_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_9) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6659164164533/10000000000000:ℚ),(39603119/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_10_valid : cap_adv320B0Span33p57_0_10.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_10) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(658977/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_11_valid : cap_adv320B0Span33p57_0_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_11) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p57_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8019922264533/10000000000000:ℚ),(1291661/3125000:ℚ),(2664481/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p57_0_12_valid : cap_adv320B0Span33p57_0_12.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p57_0_12) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p57_0 : ChartReplay 128 84 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 212026879661166760704692855341459423710072147857163572189706321725953670939703142850200395352295874820393903407727419114418350383289236537823506486715967682379924030703015304047385349716780037886741733201111621607402489972879982103038579416952452327370536977381273592447991749129768324026349516192928928603432708516491255395152441673620389659571872680934835885549018273556738529836901508833883174177766471666694435835578023188597813039722975781765224052044192983581020937618028914311178240884068719779067612212192497210613967228918995123708035633896092791558553478521507436987177860411408999186800519106724221204136581320346191993187842586329252598629047253598900769475727344776730728963272535687992958266893104858494457978843750995526753736130292167962408838168671904558055637413076322953213693529095446551462005479509973935619139296039145442151131683356405420096663886732388499772681249037841423586270717345780840485843435813544006124834199082967711940725639891893860860291643001924884739994971066924104412331054058241252785416065432231789904452738563413513184192210233298195782993615611854058475652968855535223661400431654031496924163092414054654606057153561239677860770507427058870351001586924393425960266768128897316783905603904471318957634405667334273452115167267689670423702227486539468551440142185660945164891946357212697367989293351079501454841524389200913296233140609674112390191022212978661311454060137878349760526579187597905784567393320872642324707376299296378135508953185870086359694319159122767793508079653219634873912573101353212520815913029915688868834728783335143827675597079408381085040901947113240234063767350448022313682839473536439511124984756320199235368524821256451493928499712854898995877404345576206606241591908357744070912416433180890052098136194880061743705988798833899567401351076948006304073336297372667584386672215299003126400900705071100157476675279610123102968505848199397035404202974491244714006452056792919929689060605224825865092524920346752656730278931229517247726460021270982342747597336951356441725130331278736652410028895407108012193952099454479374869794548590675293189554970279768184955754288095975204543970048537703154276051589343696 j.val
  caps := ![cap_adv320B0Span33p57_0_0,cap_adv320B0Span33p57_0_1,cap_adv320B0Span33p57_0_2,cap_adv320B0Span33p57_0_3,cap_adv320B0Span33p57_0_4,cap_adv320B0Span33p57_0_5,cap_adv320B0Span33p57_0_6,cap_adv320B0Span33p57_0_7,cap_adv320B0Span33p57_0_8,cap_adv320B0Span33p57_0_9,cap_adv320B0Span33p57_0_10,cap_adv320B0Span33p57_0_11,cap_adv320B0Span33p57_0_12]
  extra := asRow 0 0

private def leaf_adv320B0Span33p57_0_0 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3498442771250216936999337420893448056498595229595438350013906796207157789479283996605322801508947891442534784884083855689201928421662957640456205796712187538393567350092265523175394032449005735638111163492883315808430821722692653110593514596688002 (-86631917363622101727711/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_1 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3487141815179986414030741407310782638955727441595749142086749112232841382673780062229610434038158937805891428391074064592237191165643752784572569937522441636510751179428868490769174868398838514268602165115235651032055787551402977401837679826083970 (-8635207490682004482657/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_2 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3499109416411917352127430666328850437902928841679093630226502717299744774274647948286795509048623097723887511023521599845478958430944951732467781357210804774364964083966452308302652312751929910840754996963373744126577092954789805551022348628725888 (-10831053483320872055829/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_3 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3383615864051770277514871165332802857761830466235033766313783773908691261360884550797468587446441143274448781931110258006343736784760455620049733145777751418222485227525924355208684187504839224225755803906586254095638124557347599036774962929246338 (-41894229759347608045827/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_4 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3376643387038007789323537944195727982748371183978444983002212033707166761014998747070818592953601175532835195525258238200594656303249239934907729756395453918024961633530585548424534545141002990220619661031917764932174970305844833126414656065323138 (-41807900773978245070827/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_5 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3207436035117768717991117547656496707819705551481600422602544006354590298594119775784807184044989077567607082717276583212455335093998297348190519427654485724919498178749712198354099242868057955386701663616308388797606823427448348209611514174337154 (-9928215204413163837801/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_6 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3487060652941810896494803202264796382167749074648529214665265004576684432015324358278476966366919090083989774849105780424377774723494832650998158321894193209663775085559844673124056083527632036054332412768638452217313435562548754501346998082654471 (-86350062704873813511717/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_7 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3454935201281450669883633762344635882485978960440959790332720052048168645982053735702189509539999500667120146086707394865371400176229540424095324109556423094320707539118048467185592060653183763236887446267444539008897994075938621653354378324934785 (-42777270155310959529369/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_8 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3470598341137354206273615855212654597739227532330049350159940893203727200982148125077661440795349012793824737150224892353957235383536375103179309347638954093354935302069558165396760274152296333863357411785898360191809234379866003257131618592018562 (-42971203435939221486717/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_9 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3405994163286348657020506098062913798392258756431368596021068226589527292507401424036698434735250187156573625158273097755259937727097159227406296453105131276786002257923137785204494849802838690256807780841058364176920740883489744574964143875870849 (-10542826846143457630977/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_10 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3417960488218642372146477373720830459978638537991830396906175534081733114441411155418848650964405149113923449521500794833683202454870269148983237010474895133931679397779944894192715453657988229637890538893986325862112593147306327935871314247626882 (-10828205678845535394171/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_11 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3275003728633287514600879515185028199909480107462372925058195279645545823175208371609388462448405967153404119252112615496469341102404762004447062240611981793699822320335462628320626617997758301318262733102839122845583542702255691734852888962150530 (-85821746849778131640467/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_12 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3216110991660288897119651153658648347889720261276229976536293527695982400917599651946441318156438293242329383252398370289957263061744049288513150139321432366786967911094339673903520434667074928996728081674210297474913405079275572818395390870343944 (-8633334370494206010583/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_13 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2878489312692556830166512667305212892788334541734294934165672967359328926303603430361646872351751603684015032911677277017827681789748504781890785493889212288693830679881553698498995704744918448857250220233147114987551692491814840760175968128389384 (-8470746391120595644417/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_14 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2873533936091672289238362289492661485824074977018787458935181546192149444248512734718757725024525447000743199076801578307382252420772878198256282578148269229296629063679545537955768920367001995782624543458463414149516461407233168237203821883085066 (-42287644192521732858941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p57_0_15 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2127366841720304789997121860308743510939327426035726612068136745728746409794820584628735885325080397434676774580071677366401975757542072636028378133076278425632664922366042377834187154247483565052742984113717040490446298307160503637786739502010634 (-10462138026478663475421/2687500000000000000000:ℚ) true)

private def tree_adv320B0Span33p57_0 : ChartTree 84 13 :=
  .split 0 false
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.split 0 true
            (.split 1 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p57_0_0)
                  (.leaf leaf_adv320B0Span33p57_0_1))
                (.leaf leaf_adv320B0Span33p57_0_2))
              (.leaf leaf_adv320B0Span33p57_0_3))
            (.leaf leaf_adv320B0Span33p57_0_4))
          (.leaf leaf_adv320B0Span33p57_0_5))
        (.leaf leaf_adv320B0Span33p57_0_6))
      (.leaf leaf_adv320B0Span33p57_0_7))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv320B0Span33p57_0_8)
        (.leaf leaf_adv320B0Span33p57_0_9))
      (.split 0 true
        (.split 1 true
          (.split 1 true
            (.split 0 true
              (.leaf leaf_adv320B0Span33p57_0_10)
              (.leaf leaf_adv320B0Span33p57_0_11))
            (.leaf leaf_adv320B0Span33p57_0_12))
          (.leaf leaf_adv320B0Span33p57_0_13))
        (.split 1 true
          (.leaf leaf_adv320B0Span33p57_0_14)
          (.leaf leaf_adv320B0Span33p57_0_15))))

private theorem support_adv320B0Span33p57_0 : ∀ j, ((model_adv320B0Span33p57_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p57_0_0_valid : leaf_adv320B0Span33p57_0_0.Valid model_adv320B0Span33p57_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span33p57_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_1_valid : leaf_adv320B0Span33p57_0_1.Valid model_adv320B0Span33p57_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span33p57_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_2_valid : leaf_adv320B0Span33p57_0_2.Valid model_adv320B0Span33p57_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span33p57_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_3_valid : leaf_adv320B0Span33p57_0_3.Valid model_adv320B0Span33p57_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span33p57_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_4_valid : leaf_adv320B0Span33p57_0_4.Valid model_adv320B0Span33p57_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 true true) leaf_adv320B0Span33p57_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_5_valid : leaf_adv320B0Span33p57_0_5.Valid model_adv320B0Span33p57_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span33p57_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_6_valid : leaf_adv320B0Span33p57_0_6.Valid model_adv320B0Span33p57_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p57_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_7_valid : leaf_adv320B0Span33p57_0_7.Valid model_adv320B0Span33p57_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span33p57_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_8_valid : leaf_adv320B0Span33p57_0_8.Valid model_adv320B0Span33p57_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span33p57_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_9_valid : leaf_adv320B0Span33p57_0_9.Valid model_adv320B0Span33p57_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span33p57_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_10_valid : leaf_adv320B0Span33p57_0_10.Valid model_adv320B0Span33p57_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span33p57_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_11_valid : leaf_adv320B0Span33p57_0_11.Valid model_adv320B0Span33p57_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span33p57_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_12_valid : leaf_adv320B0Span33p57_0_12.Valid model_adv320B0Span33p57_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 1 true true) leaf_adv320B0Span33p57_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_13_valid : leaf_adv320B0Span33p57_0_13.Valid model_adv320B0Span33p57_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span33p57_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_14_valid : leaf_adv320B0Span33p57_0_14.Valid model_adv320B0Span33p57_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B0Span33p57_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span33p57_0_15_valid : leaf_adv320B0Span33p57_0_15.Valid model_adv320B0Span33p57_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p57_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span33p57_0_15 (by decide +kernel)

private theorem valid_adv320B0Span33p57_0 : tree_adv320B0Span33p57_0.Valid model_adv320B0Span33p57_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p57_0_0_valid,leaf_adv320B0Span33p57_0_1_valid⟩,leaf_adv320B0Span33p57_0_2_valid⟩,leaf_adv320B0Span33p57_0_3_valid⟩,leaf_adv320B0Span33p57_0_4_valid⟩,leaf_adv320B0Span33p57_0_5_valid⟩,leaf_adv320B0Span33p57_0_6_valid⟩,leaf_adv320B0Span33p57_0_7_valid⟩,⟨⟨leaf_adv320B0Span33p57_0_8_valid,leaf_adv320B0Span33p57_0_9_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span33p57_0_10_valid,leaf_adv320B0Span33p57_0_11_valid⟩,leaf_adv320B0Span33p57_0_12_valid⟩,leaf_adv320B0Span33p57_0_13_valid⟩,⟨leaf_adv320B0Span33p57_0_14_valid,leaf_adv320B0Span33p57_0_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span33p57_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p57_0.orders model_adv320B0Span33p57_0.signs := by
    simpa only [model_adv320B0Span33p57_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p57_0.orders model_adv320B0Span33p57_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p57_0.orders model_adv320B0Span33p57_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p57_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p57_0_0_valid
    · exact cap_adv320B0Span33p57_0_1_valid
    · exact cap_adv320B0Span33p57_0_2_valid
    · exact cap_adv320B0Span33p57_0_3_valid
    · exact cap_adv320B0Span33p57_0_4_valid
    · exact cap_adv320B0Span33p57_0_5_valid
    · exact cap_adv320B0Span33p57_0_6_valid
    · exact cap_adv320B0Span33p57_0_7_valid
    · exact cap_adv320B0Span33p57_0_8_valid
    · exact cap_adv320B0Span33p57_0_9_valid
    · exact cap_adv320B0Span33p57_0_10_valid
    · exact cap_adv320B0Span33p57_0_11_valid
    · exact cap_adv320B0Span33p57_0_12_valid
  have hExtra : model_adv320B0Span33p57_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p57_0.extra.bound := by
    simp only [model_adv320B0Span33p57_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p57_0.signs i (model_adv320B0Span33p57_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p57_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p57_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p57_0 valid_adv320B0Span33p57_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p57_0 p ha hb X h

#print axioms solution
