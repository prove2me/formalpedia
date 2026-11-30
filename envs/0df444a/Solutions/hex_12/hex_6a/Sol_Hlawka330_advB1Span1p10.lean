-- Prove2me | solution 1 for Hlawka330.advB1Span1p10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:15:56.699513+00:00
-- url     : https://prove2.me/submissions/42e3764f-c9de-4336-aa46-a4eccd768bd6

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridAdverse375BLower330B1Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B1Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span1N64 : supportGridAdverse375BLower330B1Span1N64.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_adv330B1Span1p10_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_0_valid : cap_adv330B1Span1p10_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_1_valid : cap_adv330B1Span1p10_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_2_valid : cap_adv330B1Span1p10_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_3_valid : cap_adv330B1Span1p10_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_4_valid : cap_adv330B1Span1p10_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_5_valid : cap_adv330B1Span1p10_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_6_valid : cap_adv330B1Span1p10_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_7_valid : cap_adv330B1Span1p10_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_8_valid : cap_adv330B1Span1p10_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_9_valid : cap_adv330B1Span1p10_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_10_valid : cap_adv330B1Span1p10_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_11_valid : cap_adv330B1Span1p10_0_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_11) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p10_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p10_0_12_valid : cap_adv330B1Span1p10_0_12.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p10_0_12) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span1p10_0 : ChartReplay 64 122 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span1N64 (by decide) (27/19:ℚ) 41445346342207033433127008366396144387088118465776910213100447983374441084994831245123672955986250804354424314958257576294151012927738025200178506427566923199020634615551561774322035289150176046933727542162304458763502129183518424788415086360125560349564952682731855912832192904621559393108526687905155841906767052038790708851863210812321774043061122422268855006575241296565574923825950128290558745012253764516414298829026656326422068946279587529970812328713112107262151875249233754042099181969956993013411176948306962181863952684326076314223384360862708497764375248104767718139155036946034878465471136806772092935645255812564938259369784606659952458041247761363131664088441093743860365623969155960825831235411288114295109924857889190492184148728973367481942571036419378331286967678371209167046637753114945347597728241644476879140008543626125895591226865780748498543754912275311642420810813396674020804119997299865272949214500939513272331742970346564764446338163891014926651527694987783968287887602836927966151420151370994199279329709013877062033466721164950354818390262606780213523466107469484548748550790050660395151641221312856090085827831580385959830589142967455742395276513427000807950294431679856183154418424621402095649667093587687286081586423750287127451515517709457375576598666573576559922063412304874170208306310200575485403794143028564559778891787805799287408686441741913523798873477288648435803727943641237087192401459003621339036647779077075705326316286599215936162650020561699557662020235905950048068508380258803495987898625379857534020843809822507234010912822400379273752567607327980348393205788461833228350476792034670018563365044696749599930441602192275284924279301131663434760330523568460039680217945921199925500475631515171783205748858456976477478832463121716612228027914441907541215113202980087171811116794508167721252457791580427803623618523573350486022653074669569881068093114738516731144849669514524513312982515352269677258795618018212333988462875780497876957646083777883518521214293557796413580026455767600531460825789194966355130246572461832664060046408319294579274126956952602595437463469380444512829236803855147978415332435772939582129791365995306849225926960515105630724227309850651918675249368124475991296366823288191588519795411823457228841432792341394105254368504009759440342141467397786476901508868419004726238555358666554814755339869357180477215057416493099314149494132806613155691044459916157193528359976577721458241285723980088422555577741354514164199092301734245992164525504544966687578568089465450248194014942144354821093014345947819085846101694370378186930422554308434048152029508736897594200882575128036988931517918858508783665235984991925273141930228654350072269629015673052072503223133722048521442915063156397494502858593136552123157265960765861638502327360121598501343977533377557380364678646943901525019364426396246137162166563753357630032472351891113955285098470174822984668340233131252066531026670884235427954618565622681007596706310305369140463322197576052927961877285858308461933694582643192994957793195254973800866975581599012072536445088032554826669349214618045531773274532433209453324400563647487891832935779 j.val
  caps := ![cap_adv330B1Span1p10_0_0,cap_adv330B1Span1p10_0_1,cap_adv330B1Span1p10_0_2,cap_adv330B1Span1p10_0_3,cap_adv330B1Span1p10_0_4,cap_adv330B1Span1p10_0_5,cap_adv330B1Span1p10_0_6,cap_adv330B1Span1p10_0_7,cap_adv330B1Span1p10_0_8,cap_adv330B1Span1p10_0_9,cap_adv330B1Span1p10_0_10,cap_adv330B1Span1p10_0_11,cap_adv330B1Span1p10_0_12]
  extra := asRow 0 0

private def leaf_adv330B1Span1p10_0_0 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3734056566344330538957777832783957343383855100381613929676551586689280508531449188467857424398424020449549117266986816779133812378101475449201941498024463044731510115953089997206013413547564563021880354911792502470130373374244416075480256944423042 (-215038188904497427449/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_1 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3709595320054350494710564976402429051949547822795355140494470105289724936608780151567752966324224735943917940690955162947818639576077085100529825022301671978235037958911385003296413096507632342761106860390789545114412617860749039181758904631242882 (-66759220951796733/15625000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_2 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3689634462567936144289210007810671922100976207585726197537118784404235284658887442763754368657444793793880878145298850134531204535386993780561394132814848146950317421229950961522890347248834907538812730575403902939677972231487271614775157772407040 (-106239997945355132793/25000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_3 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3712301361802187582539804662029708868657582587126766019646067635433615014486786050613394356454358230923912627996056154913735796533716480621664496057610430440520049667628032119241197081229354902125912628888979101596802286905760662826894348300902656 (-534463355153211890481/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_4 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3718507251578551561639778879068417390743236993450933016762494448868016561777449750225043764328311610096335311810933527110893700103891635749294573782541187112601884878348601278376282609445739960901083762778117003979771690615648453679945510688567426 (-428285456259478780179/100000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_5 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3480531494700109512882183804062402058817236339794710226246588025200476302500026683054059665244578329173736276514719260728234265802769482390210956036318868825906791623585263071409895895486879389920700876063390268603465417221196563082433020416032896 (-501095241094388109/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_6 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3161730338563045267841451744877468452276983130644397019492183137516352965671465061986389293481790221703498896622497972014817971724653517345422482465718902063556400348507094168479758026785069848060269574929844304486067278389631003613215529877807234 (-910394303162619651/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_7 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3604817397122498287247787287128018340690358716527099870600783519758284114121251192750355240000242075914820984099959293616896458357991628336458696528778304026821121981833314897329077894964931132098456105747554434825500397057904179452690367434297478 (-1037977584505474497/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_8 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3686053582535891214384397641431549945397731271380512627180159638294796749999121641244754674156126950833358800343604756259466947726746629745199784791918625111258362052543809600737689110821873096262917924828200686767228407058243091268355834095329410 (-66335554674992547/15625000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_9 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3695577721135211257760592236581972743932905047660836194986345514827487879131758226058094968760719501312484914930490171239643959124473382610010755830478554061617104159695518876957667045556046739862267929491409247832581631883762361744998631880524295 (-1064111270917418229/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_10 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3619089969452901180242425918314231797724032156943225551477813168252383504714763095394773106382262052012131535750092754190185980479465537052373854856799610446227751919042182900346812694182334961200527919088537750881488191821698992333635739779072524 (-130260910872275007/31250000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_11 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3606700616308091022829100072209057257991314442732122181985259808903661464740220602041316728616676166110174948233084410531620404087023496076433923354106579177713790639942945961526615246910358697391704902101389934717054431615022733905813244790440460 (-519259922039957847/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_12 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3734438831109240907173900670672628968900802206286817462987991178004471452816839548992795739843255146553981069380744416494108195604209332399221015078128131008683792897253985153750705149005949881173380915453117295171983767894784644463822060030386306 (-1075301012847674742297/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_13 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3636996818024674363026006625045115438109052087331415912676198923728889981168156918246557475298567797036619904019398828667942938959645706359232936796411416616057143324737123629815096263303653750247026265071445880391322636934792646994112271043735682 (-1047243387657532121007/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_14 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3624775337352597939235502154927282716853966137835618515629893494212034830439840701491974714897957224950520824253420921371693119078269982545090934187609533426445287547644402666904018492096890346344052578324462439542277391494838636202124690787451010 (-32616384812848940157/7812500000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_15 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3646663068681594846285165372569664052491443617404357437740731584912392921799701096395144082960844565343166414676330879912965153586206647829419294514910993074091229600939422753893040612746203137655433764498519623442657741746554363923872803636478082 (-262506676408270959/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_16 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3209677295422089228381174523660873984386102860894616496008219422530844254876322848262723720206904625354473283492494812136612057880954702857876401979405273617831170391884344781311440125458491079352736492196667090727369988758922681746361286175314050 (-265884806246138502657/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_17 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 3305661930602168937938232696427079680393948269921435217154944066926965750678513275264652914970960880116636008043675581725079902500706417432813857674463074249037402493748266117285528769462306156356686259608442884804831861304264656351216949287977479 (-213153869690951833689/50000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_18 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 2446596860582515788743106397032067194957524775072466126331838743475506782570116190872873441093170274496704592934166640797080067768504589945935849059210426423796156114899959115434788404710539957719250348309199887141044770268835655185883136518521088 (-134169417341605161/31250000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_19 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 1763015515255776931079120435404471422012126001946706603862877405772167745514619000127616337141797067698615033930837190579806748781053639672715510250991066733837170928274988890256066514861092461734402325038097549969520950326424111512961002000846978 (-134504557172437133877/31250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p10_0_20 : ReplayLeaf 122 13 := (decodeReplayLeaf 16 2422716174346029500433775919535876023418153335067663453383026915681745499060168700760922929754561534951861246601284490827976909525181075267416977211128181648880694379979451112243729145608051762280323687370025783010244591241067092262253714373779586 (-2135211856534337393481/500000000000000000000:ℚ) true)

private def tree_adv330B1Span1p10_0 : ChartTree 122 13 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_adv330B1Span1p10_0_0)
                      (.leaf leaf_adv330B1Span1p10_0_1))
                    (.leaf leaf_adv330B1Span1p10_0_2))
                  (.leaf leaf_adv330B1Span1p10_0_3))
                (.leaf leaf_adv330B1Span1p10_0_4))
              (.leaf leaf_adv330B1Span1p10_0_5))
            (.leaf leaf_adv330B1Span1p10_0_6))
          (.leaf leaf_adv330B1Span1p10_0_7))
        (.leaf leaf_adv330B1Span1p10_0_8))
      (.split 1 true
        (.leaf leaf_adv330B1Span1p10_0_9)
        (.split 2 true
          (.leaf leaf_adv330B1Span1p10_0_10)
          (.leaf leaf_adv330B1Span1p10_0_11))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv330B1Span1p10_0_12)
        (.split 1 true
          (.leaf leaf_adv330B1Span1p10_0_13)
          (.leaf leaf_adv330B1Span1p10_0_14)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B1Span1p10_0_15)
          (.leaf leaf_adv330B1Span1p10_0_16))
        (.split 1 true
          (.leaf leaf_adv330B1Span1p10_0_17)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B1Span1p10_0_18)
              (.leaf leaf_adv330B1Span1p10_0_19))
            (.leaf leaf_adv330B1Span1p10_0_20)))))

private theorem support_adv330B1Span1p10_0 : ∀ j, ((model_adv330B1Span1p10_0.support j).witness).Valid supportGridAdverse375BLower330B1Span1N64 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span1p10_0_0_valid : leaf_adv330B1Span1p10_0_0.Valid model_adv330B1Span1p10_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_adv330B1Span1p10_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_1_valid : leaf_adv330B1Span1p10_0_1.Valid model_adv330B1Span1p10_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_adv330B1Span1p10_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_2_valid : leaf_adv330B1Span1p10_0_2.Valid model_adv330B1Span1p10_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span1p10_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_3_valid : leaf_adv330B1Span1p10_0_3.Valid model_adv330B1Span1p10_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv330B1Span1p10_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_4_valid : leaf_adv330B1Span1p10_0_4.Valid model_adv330B1Span1p10_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span1p10_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_5_valid : leaf_adv330B1Span1p10_0_5.Valid model_adv330B1Span1p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p10_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_6_valid : leaf_adv330B1Span1p10_0_6.Valid model_adv330B1Span1p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span1p10_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_7_valid : leaf_adv330B1Span1p10_0_7.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p10_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_8_valid : leaf_adv330B1Span1p10_0_8.Valid model_adv330B1Span1p10_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span1p10_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_9_valid : leaf_adv330B1Span1p10_0_9.Valid model_adv330B1Span1p10_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B1Span1p10_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_10_valid : leaf_adv330B1Span1p10_0_10.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B1Span1p10_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_11_valid : leaf_adv330B1Span1p10_0_11.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B1Span1p10_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_12_valid : leaf_adv330B1Span1p10_0_12.Valid model_adv330B1Span1p10_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv330B1Span1p10_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_13_valid : leaf_adv330B1Span1p10_0_13.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span1p10_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_14_valid : leaf_adv330B1Span1p10_0_14.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span1p10_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_15_valid : leaf_adv330B1Span1p10_0_15.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B1Span1p10_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_16_valid : leaf_adv330B1Span1p10_0_16.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p10_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_17_valid : leaf_adv330B1Span1p10_0_17.Valid model_adv330B1Span1p10_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span1p10_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_18_valid : leaf_adv330B1Span1p10_0_18.Valid model_adv330B1Span1p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span1p10_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_19_valid : leaf_adv330B1Span1p10_0_19.Valid model_adv330B1Span1p10_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p10_0_19 (by decide +kernel)
private theorem leaf_adv330B1Span1p10_0_20_valid : leaf_adv330B1Span1p10_0_20.Valid model_adv330B1Span1p10_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p10_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span1p10_0_20 (by decide +kernel)

private theorem valid_adv330B1Span1p10_0 : tree_adv330B1Span1p10_0.Valid model_adv330B1Span1p10_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span1p10_0_0_valid,leaf_adv330B1Span1p10_0_1_valid⟩,leaf_adv330B1Span1p10_0_2_valid⟩,leaf_adv330B1Span1p10_0_3_valid⟩,leaf_adv330B1Span1p10_0_4_valid⟩,leaf_adv330B1Span1p10_0_5_valid⟩,leaf_adv330B1Span1p10_0_6_valid⟩,leaf_adv330B1Span1p10_0_7_valid⟩,leaf_adv330B1Span1p10_0_8_valid⟩,⟨leaf_adv330B1Span1p10_0_9_valid,⟨leaf_adv330B1Span1p10_0_10_valid,leaf_adv330B1Span1p10_0_11_valid⟩⟩⟩,⟨⟨leaf_adv330B1Span1p10_0_12_valid,⟨leaf_adv330B1Span1p10_0_13_valid,leaf_adv330B1Span1p10_0_14_valid⟩⟩,⟨⟨leaf_adv330B1Span1p10_0_15_valid,leaf_adv330B1Span1p10_0_16_valid⟩,⟨leaf_adv330B1Span1p10_0_17_valid,⟨⟨leaf_adv330B1Span1p10_0_18_valid,leaf_adv330B1Span1p10_0_19_valid⟩,leaf_adv330B1Span1p10_0_20_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span1p10_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span1p10_0.orders model_adv330B1Span1p10_0.signs := by
    simpa only [model_adv330B1Span1p10_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span1p10_0.orders model_adv330B1Span1p10_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span1p10_0.orders model_adv330B1Span1p10_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span1p10_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span1p10_0_0_valid
    · exact cap_adv330B1Span1p10_0_1_valid
    · exact cap_adv330B1Span1p10_0_2_valid
    · exact cap_adv330B1Span1p10_0_3_valid
    · exact cap_adv330B1Span1p10_0_4_valid
    · exact cap_adv330B1Span1p10_0_5_valid
    · exact cap_adv330B1Span1p10_0_6_valid
    · exact cap_adv330B1Span1p10_0_7_valid
    · exact cap_adv330B1Span1p10_0_8_valid
    · exact cap_adv330B1Span1p10_0_9_valid
    · exact cap_adv330B1Span1p10_0_10_valid
    · exact cap_adv330B1Span1p10_0_11_valid
    · exact cap_adv330B1Span1p10_0_12_valid
  have hExtra : model_adv330B1Span1p10_0.extra.eval (chartPoint p X)≤model_adv330B1Span1p10_0.extra.bound := by
    simp only [model_adv330B1Span1p10_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span1p10_0.signs i (model_adv330B1Span1p10_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span1p10_0 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridAdverse375BLower330B1Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span1N64,support_adv330B1Span1p10_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span1p10_0 valid_adv330B1Span1p10_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span1p10_0 p ha hb X h

#print axioms solution
