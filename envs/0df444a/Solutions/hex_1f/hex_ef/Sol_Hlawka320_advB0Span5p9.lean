-- Prove2me | solution 1 for Hlawka320.advB0Span5p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:11:57.594993+00:00
-- url     : https://prove2.me/submissions/d0d6afea-4a95-408c-b45e-25232bf43f88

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
private def cap_adv320B0Span5p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_0_valid : cap_adv320B0Span5p9_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_1_valid : cap_adv320B0Span5p9_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_2_valid : cap_adv320B0Span5p9_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_3_valid : cap_adv320B0Span5p9_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_4_valid : cap_adv320B0Span5p9_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_5_valid : cap_adv320B0Span5p9_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2136837773077/2500000000000:ℚ),(3856957/12500000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_6_valid : cap_adv320B0Span5p9_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976833640209/10000000000000:ℚ),(13077109/25000000:ℚ),(1870653/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_7_valid : cap_adv320B0Span5p9_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_8_valid : cap_adv320B0Span5p9_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_9_valid : cap_adv320B0Span5p9_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_10_valid : cap_adv320B0Span5p9_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p9_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p9_0_11_valid : cap_adv320B0Span5p9_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p9_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p9_0 : ChartReplay 64 77 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 14613658598719334762970343897928363762707828372861729961169905757375645391815718611866950622913916216104641053819109421386125352410304767442894369165262057404816738108666582785270118572611274531582550458655322531141258163902581392902551573631843992238010162513946075102484242159115259227251479161973757338912102431719047934183640972544200546882762134813585312748980150609957956571696378178078199489033116404850661933549994284807692493820502326410630647332999419423592260997977683516385602797398122021523738434280239932777644259340495853083734647880514194311766441605510596314184388417127271138252423257109101550036367540992431075769680144135183188957600727370889417660745246122956300790179383875825828703010607726316288510647738933179546295657108252575120764310290009926514030202445383469726201008353829576252700150253159147136994801068041550240516987354481348430636169961785819967955377221888588240333249832032877075775227224609383223236418449634086285603087009353996756864861198348955027531882653954785230015978752063165109380675965816686673349298288452219668168864226398707356475793079786956497671482823001737520035599008666419763764352359959741694652974968192083027183516203754676290670765046762794014777436485334235841711925287125738131444844853188649538954668907649061459773909084442274652981300826420149577693652288593325730588014861744915433935073587140638894159006407861849258979582282015952784550779516068526571280243073966749584552501776428692552691069952064862693838427904995729978690699059101884541504738817136598577334110100040376825665555422733251269956086463948553336794664993547035418090306758762244726693131975530477499325632468100523702187306254561884865224133283693234885619818340100428621368853312319745746380840749181330484775817292570708423210119749493489195145615201586516505699460172537147657276820188547855428333542505882874316311492369703584457262038821167639653591274685607798386830015016021054378968593593969615297712316487423358998331908992198993004226145615507262 j.val
  caps := ![cap_adv320B0Span5p9_0_0,cap_adv320B0Span5p9_0_1,cap_adv320B0Span5p9_0_2,cap_adv320B0Span5p9_0_3,cap_adv320B0Span5p9_0_4,cap_adv320B0Span5p9_0_5,cap_adv320B0Span5p9_0_6,cap_adv320B0Span5p9_0_7,cap_adv320B0Span5p9_0_8,cap_adv320B0Span5p9_0_9,cap_adv320B0Span5p9_0_10,cap_adv320B0Span5p9_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span5p9_0_0 : ReplayLeaf 77 12 := (decodeReplayLeaf 11 1913948928359091695075679617936920026844946537436392768566994452044219011146684706905502311078532111849782280417029362715803980024304533852371562765554451928956124463360 (-124204845496524382113/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_1 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 3118817940976275769660651515471575412127502199180876912100800904371822841580196213315796979147120906828687635579132585445395025710349420026466045531980627558634448485938332321673357655858005967675953865569234241367743066086774494667918907584217346 (-496794660313742127/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_2 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 3078831186815795179860811331977533444657268604567393646544619009124280329433305434450477618486538505883313814103217542509723119991962382124493742414553100928233908959487958193280867368381827966574361536065132742451790871633788176434139067941847296 (-990940955412319767/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_3 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 3036492577080362571592528794681267727430757086659053317791417219319528960728170942122621484443521504973520319473075526732940452444986766556765106501822400550309071570713593041009623028461856571810072327750745145079942150497857121433249893300502787 (-992085639592379189721/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_4 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2310153110141408222939755278703818100455995714422285943250803201401668026781840523071868862624831473734431319272423553617305773631169107434992559435318749128875513796368519527528528653318372314405640202240108198195489980675185255277497301882044675 (-497050671422665541271/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_5 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2788884743118968735218694664759440014292143041891150971292656929228260325517366349151905679383499759857277492824321425763375028002377488273310428035777807621510022950063324866003610090909399073139210346885121373816743247276615540315446152956412166 (-246813543272302766397/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_6 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2876828898957976196397523011134835731030278202376054157589892158779912342743655172656534979507699079964196427266834247081954645462521899771888155062860615613313386827749310124617347182592660058408752016154221923178292785717287282207092620111777921 (-1980052526290006588707/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_7 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2816685752997223629161487377629315738406867039811234990645741760928321421399772138163039793389023206891421406936338149761692700519425815138655285689680708366896970634456350105789905931219535776836376032057821818075172217560922014119126767919440002 (-98755655880947103291/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_8 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2849473526028674381876465939696985808857877945864324381861275856825127172976389404179848809740288541185300491933057445618522737813100990248110136874219325558280396945570154969967503391489080492892955351128831168384867260819104652265537166800400514 (-1979755297675993562451/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_9 : ReplayLeaf 77 12 := (decodeReplayLeaf 11 3024216926243314032400302096891003518213161508527662358710420232417409752215353867379361751359213560909392637295949479196920619817212947031205301240788775297152853934344 (-1979869903546010503353/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_10 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2828640955889818160841018522023236736783443822642475419872330677487663522841482085824198600745267235090678365639319967935237290446812083666910051754469482678338397784791424845852060711742147910177425038348523285004290422572012603215837223158096128 (-479203516189692346713/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_11 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2835220983788502086279330241286589373816145631295770222373768502901779249504159841938730927067818545305168741909051073704288192760333164489858902289632118089588958122493357046299745267585898724776346432526229793614114416140611506333775841945837697 (-962550442270362783/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_12 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2831614942420745702855500138857238207389065437775814726273388428405965655142206716633785999747164414729234695603427875621118348210960393674696776488621535417568393748082998458494720869927512860028429321389403931525845691268797914649165350160638210 (-1919018497461292167417/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_13 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2105823789434238940197354142417398742853516583237965314439740500202020371012897475311125167089186854017276895237844583205570024262142240192389579028355663398616693609068943672352452696601195702314347194027981971302664951113368986392685376334074114 (-1988728909753578296289/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_14 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2828159035565454557801900750082371025859265534553651446726499274284640898355286753360157233450544457195590171575793939564864830098615900467100366196782328388369813497545303037015949269159921277002660321922362466655755354331073115509988558315643010 (-958383007094791201257/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_15 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2837607325500599902276026240717617336507532030604453968822451969526130805998940904109274145804040811998944350675427610085196271951053430246987298435771356097293409472625313771217135113721852602948030735100978432918035742637464059830075482125500546 (-962243464964179569/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_16 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2827101113400587529753682827843335402447648863801275387098037497723292006020366381429550001414996630244977069674194472797142854357447895697676569335103821950902790863764645882552267342365372154660681750186952053809457655210689490646539019469340801 (-1917485769425035385199/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_17 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2080805321141280359673314417788105467624062853111681222823237710506841426497902775691738550098552201370183057301964586555982800675641704885418437804460769382093391150441898093629864536805513567207292112262253430165475465247003381481961381225464074 (-124274743603401881559/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_18 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 1891102368233427906778751544519551016993051079101591850645898502637642095455377294833499611512478838742683503112356380490195665635778421494204399409850020931084160945929175711490724503129507231605538162701671672887063279087102355926384202378785035 (-122034692504002101/31250000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_19 : ReplayLeaf 77 12 := (decodeReplayLeaf 16 2082907334550450783161283394828182013274105403808471636486865547548098374562426203894088576459257185564509492428571388747272457638322971684021082109290500297249862653318676021767062661658201189212940018886895099510576031544638169035006549590888578 (-471595522152319623/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_0_20 : ReplayLeaf 77 12 := (decodeReplayLeaf 12 6459724377854501641829756398587919543112072658442392596589043637873963234410782335802889693953558577810614519268704312903758178072325992102216338602670188765564724575307406453509300353 (-1959624192229937137533/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p9_0 : ChartTree 77 12 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_0_0)
          (.leaf leaf_adv320B0Span5p9_0_1))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_0_2)
          (.split 1 true
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B0Span5p9_0_3)
                (.leaf leaf_adv320B0Span5p9_0_4))
              (.split 0 false
                (.leaf leaf_adv320B0Span5p9_0_5)
                (.leaf leaf_adv320B0Span5p9_0_6)))
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B0Span5p9_0_7)
                (.leaf leaf_adv320B0Span5p9_0_8))
              (.leaf leaf_adv320B0Span5p9_0_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_0_10)
          (.leaf leaf_adv320B0Span5p9_0_11))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_0_12)
          (.leaf leaf_adv320B0Span5p9_0_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_0_14)
          (.leaf leaf_adv320B0Span5p9_0_15))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_0_16)
          (.leaf leaf_adv320B0Span5p9_0_17)))
      (.split 1 false
        (.leaf leaf_adv320B0Span5p9_0_18)
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_0_19)
          (.leaf leaf_adv320B0Span5p9_0_20))))

private theorem support_adv320B0Span5p9_0 : ∀ j, ((model_adv320B0Span5p9_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p9_0_0_valid : leaf_adv320B0Span5p9_0_0.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p9_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_1_valid : leaf_adv320B0Span5p9_0_1.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p9_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_2_valid : leaf_adv320B0Span5p9_0_2.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p9_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_3_valid : leaf_adv320B0Span5p9_0_3.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p9_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_4_valid : leaf_adv320B0Span5p9_0_4.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p9_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_5_valid : leaf_adv320B0Span5p9_0_5.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p9_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_6_valid : leaf_adv320B0Span5p9_0_6.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span5p9_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_7_valid : leaf_adv320B0Span5p9_0_7.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p9_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_8_valid : leaf_adv320B0Span5p9_0_8.Valid model_adv320B0Span5p9_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span5p9_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_9_valid : leaf_adv320B0Span5p9_0_9.Valid model_adv320B0Span5p9_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p9_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_10_valid : leaf_adv320B0Span5p9_0_10.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p9_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_11_valid : leaf_adv320B0Span5p9_0_11.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p9_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_12_valid : leaf_adv320B0Span5p9_0_12.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p9_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_13_valid : leaf_adv320B0Span5p9_0_13.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p9_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_14_valid : leaf_adv320B0Span5p9_0_14.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p9_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_15_valid : leaf_adv320B0Span5p9_0_15.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p9_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_16_valid : leaf_adv320B0Span5p9_0_16.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p9_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_17_valid : leaf_adv320B0Span5p9_0_17.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p9_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_18_valid : leaf_adv320B0Span5p9_0_18.Valid model_adv320B0Span5p9_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p9_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_19_valid : leaf_adv320B0Span5p9_0_19.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p9_0_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_0_20_valid : leaf_adv320B0Span5p9_0_20.Valid model_adv320B0Span5p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p9_0_20 (by decide +kernel)

private theorem valid_adv320B0Span5p9_0 : tree_adv320B0Span5p9_0.Valid model_adv320B0Span5p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p9_0_0_valid,leaf_adv320B0Span5p9_0_1_valid⟩,⟨leaf_adv320B0Span5p9_0_2_valid,⟨⟨⟨leaf_adv320B0Span5p9_0_3_valid,leaf_adv320B0Span5p9_0_4_valid⟩,⟨leaf_adv320B0Span5p9_0_5_valid,leaf_adv320B0Span5p9_0_6_valid⟩⟩,⟨⟨leaf_adv320B0Span5p9_0_7_valid,leaf_adv320B0Span5p9_0_8_valid⟩,leaf_adv320B0Span5p9_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B0Span5p9_0_10_valid,leaf_adv320B0Span5p9_0_11_valid⟩,⟨leaf_adv320B0Span5p9_0_12_valid,leaf_adv320B0Span5p9_0_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p9_0_14_valid,leaf_adv320B0Span5p9_0_15_valid⟩,⟨leaf_adv320B0Span5p9_0_16_valid,leaf_adv320B0Span5p9_0_17_valid⟩⟩,⟨leaf_adv320B0Span5p9_0_18_valid,⟨leaf_adv320B0Span5p9_0_19_valid,leaf_adv320B0Span5p9_0_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p9_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p9_0.orders model_adv320B0Span5p9_0.signs := by
    simpa only [model_adv320B0Span5p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p9_0.orders model_adv320B0Span5p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p9_0.orders model_adv320B0Span5p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p9_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p9_0_0_valid
    · exact cap_adv320B0Span5p9_0_1_valid
    · exact cap_adv320B0Span5p9_0_2_valid
    · exact cap_adv320B0Span5p9_0_3_valid
    · exact cap_adv320B0Span5p9_0_4_valid
    · exact cap_adv320B0Span5p9_0_5_valid
    · exact cap_adv320B0Span5p9_0_6_valid
    · exact cap_adv320B0Span5p9_0_7_valid
    · exact cap_adv320B0Span5p9_0_8_valid
    · exact cap_adv320B0Span5p9_0_9_valid
    · exact cap_adv320B0Span5p9_0_10_valid
    · exact cap_adv320B0Span5p9_0_11_valid
  have hExtra : model_adv320B0Span5p9_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p9_0.extra.bound := by
    simp only [model_adv320B0Span5p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p9_0.signs i (model_adv320B0Span5p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p9_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p9_0 valid_adv320B0Span5p9_0
private def model_adv320B0Span5p9_1 : ChartReplay 64 89 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 617102092754394080987649175827181313523899284824414511109964589602674902822799646367201799091329624434472903738258623268958505663905195090146934653862997213040534104209883183185645211111428511221143870134595942935517657548630527314336992273878907979150349512966736606457959926428734037186061244144467032361214233680899887636705484107650504881889501882733036527720208485682362635491704938424407771771598163244853306171992838756390636014332866923545371051134627816484534635133606965392692389820931888914037476504678292450026303694435783750764667701980266774496551199779824007001025106217311957089291975239443880015555064117704189518960182848670926502748455483698356005196795024418292846063428604408497488108316410217219428691216913559078556148063730214188463090113299659491840500833961688793476627570705536167267453520471244723098888176450561922882370490012848949255131523798822417999277970572756200434640615632269128948445138547187458370816415989209275262375123701192505465222125398590855250120737769971949467480939302255053802961202291446975198838618227684935597747274424795650285520933873591059477747833498541444932884109071383482568553037569260766229630002708655612322164679533550207690969588150790941624852064728817517240817794213527920395072225587319899574678918922797150401873064817568980257357788105388883768090521829355336245749302769281432777287830118920367406428185909317572784320266351003541262183596925466727028282323118806741462718125021044417496072581724625990655241266027690651710478432221142227443489274671166392348189299794622177318884677538890868698617136508254406114543249518316607385379139047107303566132485310793073112266515423799239520220281257268746982162433811296617725953383770696950941148543402704083558325797877113959145540228173795138711390636984687914410750499084430529841396038980660858059014033640140801459475465898928670168937300562370945037050202528133988473271353938351205692251115881994984461895914105853217543013328756374184608590543621995538506927549795304652290594519304707628236814996857749308192554954838306070956245070640123061505103036931062070946228961156037228313177818600873840859592902915899224810785503849641999009085430673829910770742341751557849437546915334580939355039909993161927746795458253586241622787918696574165390846885136184957894026808268537827330 j.val
  caps := ![cap_adv320B0Span5p9_0_0,cap_adv320B0Span5p9_0_2,cap_adv320B0Span5p9_0_1,cap_adv320B0Span5p9_0_4,cap_adv320B0Span5p9_0_3,cap_adv320B0Span5p9_0_5,cap_adv320B0Span5p9_0_6,cap_adv320B0Span5p9_0_7,cap_adv320B0Span5p9_0_8,cap_adv320B0Span5p9_0_9,cap_adv320B0Span5p9_0_10,cap_adv320B0Span5p9_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span5p9_1_0 : ReplayLeaf 89 12 := (decodeReplayLeaf 13 31002804565545234403717716340524003993437599703026441522543705849735154195837082247075131478884653072603515596052455645243619475072709482062481092983232197310457919236405766929048688293879875709370624 (-198878368524908560683/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_1 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3116873407314218424322993420550303064740611683203300141563711116180499480587308507889784925320738339136642088491457553389232430549561261340651878896441213595683024994793678573139044963726861291733879113991836182628207818711865598329224874584375552 (-124176858604358714571/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_2 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3078542638909984733445697835469868143650281612348844471724197563014296933377605630896757436349232561544279014678357523182785155153578093733497026120787482780128810631897984613671330952003663432179786937758864936899849736823232322167551951763079425 (-991134673986343548207/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_3 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3015436836833455511237140029243685321141766695195348747081177634202712731417643042847439366262260404275173778150435397672059999410926663134120461165536165979893562738712026831074338821682091160411899328328397308121680600888705741500343040848867458 (-992422048473827589/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_4 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3044476508533411861970941160853098152910161945459671255503062384089693353424242540071150334108226231293541706696876277634108277430365460078149942407243515211337275542726723254038647204300784924793539682267389268012909308669047924690114970397638917 (-79495039995612763317/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_5 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2990083118486724355752973304057888061809458054695976226671180865139975819194139216112624631757774377501593560613382412412717962376096667121004810640071625560569590260340285789990654988055781201395561624416460201357778652171256372389402182548472068 (-246915612274891403289/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_6 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3019935610727276239009348391152924431150118957918743794717597448290005141236124342423188910483811803789822945213481999899365052506980949437518680504236044292822456473137232458106038125518306586271353115517803650799073909931359050381541832668152068 (-124188877234286160489/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_7 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2875942157226128737597301089085843220738687617564268772307370636924650432037361178161708829877662123621519242242681969828965819887500517753082922347615212515554113363277884500619978941914781978247405158056041222692317394365397099675034245950218502 (-247041369879156731937/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_8 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2969039594250633748848378872043397007434720503751495828833113680913109517837992614710794186612033646509083683204963695571286556169605512835869151060288883153794874930539873953387317081695544312281712480041751179127900072556083639279335803783414023 (-9931892352541011/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_9 : ReplayLeaf 89 12 := (decodeReplayLeaf 11 233762566254363016513177919619762091154837424458038260379726125447380689475756180670173135186536483209342585327876387197526587577978886265461390072319952455801915506952 (-1980024175782954046647/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_10 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2819429640936353928070983853512398570388404592268035154786065411374966408946760589937422840225944551220326890257328010961317410242026726441708606671653533192976049239369858571216652317093527559410981552423635008639876058403852600874592719694795008 (-958966622957854589763/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_11 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2837555778623401932233102800471454278263631362977163917252304339037657774860118314437165052025169437389280196525806286771165289364175690952319921226259637224089908111772409884293514971223274647764442041628549014572155942237946415943076330205356161 (-481178530438201689/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_12 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2838411055662144217441797335807958894477782617115386541356251797261733442211368642842311716611379873881191617290485839765533037749686491002300277577786389912054268383119702895565088213274113180324640264422526347908228306478543854782790867111813377 (-3833504507253401559/1000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_13 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2407788886348498555553603704297888774395389651179086012537345821431239255717487494615766831903426709630455051503947903899440203309428166412840391161597902958530351894714924110347189151752245029589872360489977620025853263535260446518675421031760129 (-24833031449188478553/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_14 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2820222822090689841241155201855213473202203580140120282649945076842350136947739400938695705595591395565156122998574716098026602495854238243509214593249446631255023060726043209669933388267331239695057764845968739598749514195553111176416134924882050 (-59935994012749693341/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_15 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2847623829243766048015762825614715546303017626506921798186615379149946559038587254179464767546064954968431257781621256112093904097622313397858444436333739669005677147175783576354731739423333731236334265795316015132140736983340514768422468489773322 (-481645210356592047/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_16 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2845298411304162259406713626988214866593256757227756574300018588196797350197058423528337956233350259849307824466407423688758828269029628264047182902234816473322457413202580193753662437968493001694583744601200754476279643645316368549311425879330945 (-960315591736268463/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_17 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2404982016929296170925642694591476980951259998464109102009596465948741384736886336152130097746558761365961476477553614924441944401488939919339384303908752425859389766530574914825808146311550348566745423090559578843275796359717145025837001152352522 (-993208928175859767/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_18 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 1823838538219369317662229926528281364104089723534390179089375871848672850325811093838342459935310635655440363748493476601377822440125897680366836403225018633629898671087598799183582180910112008418237645154003101249156802200580346685655650948997250 (-488775532344229221/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_19 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2097737858197911347686711878421825876112087719319979159038619128538745036321103502304767175506463468174590064404660286315328409732324254979603460591153642070762216446841904348834043255429299095597464872618103835030807237463292097066295284848066826 (-943032087553591779/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p9_1_20 : ReplayLeaf 89 12 := (decodeReplayLeaf 14 89876226957362809616988102428573105737459625761934791166822189053903845074784935739185749449217796842635750197170732780199189804078381244406301715889970408509137882286675410841169026437462124410552080916116073160833 (-122725765383097353/31250000000000000:ℚ) true)

private def tree_adv320B0Span5p9_1 : ChartTree 89 12 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_1_0)
          (.leaf leaf_adv320B0Span5p9_1_1))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_1_2)
          (.split 0 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p9_1_3)
                (.leaf leaf_adv320B0Span5p9_1_4))
              (.split 1 false
                (.leaf leaf_adv320B0Span5p9_1_5)
                (.leaf leaf_adv320B0Span5p9_1_6)))
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv320B0Span5p9_1_7)
                (.leaf leaf_adv320B0Span5p9_1_8))
              (.leaf leaf_adv320B0Span5p9_1_9)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_1_10)
          (.leaf leaf_adv320B0Span5p9_1_11))
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_1_12)
          (.leaf leaf_adv320B0Span5p9_1_13))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_1_14)
          (.leaf leaf_adv320B0Span5p9_1_15))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p9_1_16)
          (.leaf leaf_adv320B0Span5p9_1_17)))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p9_1_18)
        (.split 1 false
          (.leaf leaf_adv320B0Span5p9_1_19)
          (.leaf leaf_adv320B0Span5p9_1_20))))

private theorem support_adv320B0Span5p9_1 : ∀ j, ((model_adv320B0Span5p9_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p9_1_0_valid : leaf_adv320B0Span5p9_1_0.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p9_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_1_valid : leaf_adv320B0Span5p9_1_1.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p9_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_2_valid : leaf_adv320B0Span5p9_1_2.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p9_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_3_valid : leaf_adv320B0Span5p9_1_3.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p9_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_4_valid : leaf_adv320B0Span5p9_1_4.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p9_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_5_valid : leaf_adv320B0Span5p9_1_5.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p9_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_6_valid : leaf_adv320B0Span5p9_1_6.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p9_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_7_valid : leaf_adv320B0Span5p9_1_7.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p9_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_8_valid : leaf_adv320B0Span5p9_1_8.Valid model_adv320B0Span5p9_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p9_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_9_valid : leaf_adv320B0Span5p9_1_9.Valid model_adv320B0Span5p9_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p9_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_10_valid : leaf_adv320B0Span5p9_1_10.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p9_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_11_valid : leaf_adv320B0Span5p9_1_11.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p9_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_12_valid : leaf_adv320B0Span5p9_1_12.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p9_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_13_valid : leaf_adv320B0Span5p9_1_13.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p9_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_14_valid : leaf_adv320B0Span5p9_1_14.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p9_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_15_valid : leaf_adv320B0Span5p9_1_15.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p9_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_16_valid : leaf_adv320B0Span5p9_1_16.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p9_1_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_17_valid : leaf_adv320B0Span5p9_1_17.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p9_1_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_18_valid : leaf_adv320B0Span5p9_1_18.Valid model_adv320B0Span5p9_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p9_1_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_19_valid : leaf_adv320B0Span5p9_1_19.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p9_1_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p9_1_20_valid : leaf_adv320B0Span5p9_1_20.Valid model_adv320B0Span5p9_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p9_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B0Span5p9_1_20 (by decide +kernel)

private theorem valid_adv320B0Span5p9_1 : tree_adv320B0Span5p9_1.Valid model_adv320B0Span5p9_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p9_1_0_valid,leaf_adv320B0Span5p9_1_1_valid⟩,⟨leaf_adv320B0Span5p9_1_2_valid,⟨⟨⟨leaf_adv320B0Span5p9_1_3_valid,leaf_adv320B0Span5p9_1_4_valid⟩,⟨leaf_adv320B0Span5p9_1_5_valid,leaf_adv320B0Span5p9_1_6_valid⟩⟩,⟨⟨leaf_adv320B0Span5p9_1_7_valid,leaf_adv320B0Span5p9_1_8_valid⟩,leaf_adv320B0Span5p9_1_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv320B0Span5p9_1_10_valid,leaf_adv320B0Span5p9_1_11_valid⟩,⟨leaf_adv320B0Span5p9_1_12_valid,leaf_adv320B0Span5p9_1_13_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p9_1_14_valid,leaf_adv320B0Span5p9_1_15_valid⟩,⟨leaf_adv320B0Span5p9_1_16_valid,leaf_adv320B0Span5p9_1_17_valid⟩⟩,⟨leaf_adv320B0Span5p9_1_18_valid,⟨leaf_adv320B0Span5p9_1_19_valid,leaf_adv320B0Span5p9_1_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p9_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p9_1.orders model_adv320B0Span5p9_1.signs := by
    simpa only [model_adv320B0Span5p9_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p9_1.orders model_adv320B0Span5p9_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p9_1.orders model_adv320B0Span5p9_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p9_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p9_0_0_valid
    · exact cap_adv320B0Span5p9_0_2_valid
    · exact cap_adv320B0Span5p9_0_1_valid
    · exact cap_adv320B0Span5p9_0_4_valid
    · exact cap_adv320B0Span5p9_0_3_valid
    · exact cap_adv320B0Span5p9_0_5_valid
    · exact cap_adv320B0Span5p9_0_6_valid
    · exact cap_adv320B0Span5p9_0_7_valid
    · exact cap_adv320B0Span5p9_0_8_valid
    · exact cap_adv320B0Span5p9_0_9_valid
    · exact cap_adv320B0Span5p9_0_10_valid
    · exact cap_adv320B0Span5p9_0_11_valid
  have hExtra : model_adv320B0Span5p9_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p9_1.extra.bound := by
    simp only [model_adv320B0Span5p9_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p9_1.signs i (model_adv320B0Span5p9_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p9_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p9_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p9_1 valid_adv320B0Span5p9_1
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
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p9_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p9_1 p ha hb X h

#print axioms solution
