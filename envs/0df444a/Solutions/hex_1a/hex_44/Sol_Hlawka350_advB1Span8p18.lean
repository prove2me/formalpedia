-- Prove2me | solution 1 for Hlawka350.advB1Span8p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:14:36.803527+00:00
-- url     : https://prove2.me/submissions/e41df7a5-b9de-475e-8998-07d1c4670fa0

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
private def cap_adv350B1Span8_45_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_0_valid : cap_adv350B1Span8_45_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_1_valid : cap_adv350B1Span8_45_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(814943/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_2_valid : cap_adv350B1Span8_45_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_3_valid : cap_adv350B1Span8_45_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_4_valid : cap_adv350B1Span8_45_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_4) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_5_valid : cap_adv350B1Span8_45_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_5) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_6_valid : cap_adv350B1Span8_45_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_7_valid : cap_adv350B1Span8_45_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_8_valid : cap_adv350B1Span8_45_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_8) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_9_valid : cap_adv350B1Span8_45_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_10_valid : cap_adv350B1Span8_45_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_10) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_11_valid : cap_adv350B1Span8_45_11.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_11) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_12_valid : cap_adv350B1Span8_45_12.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_12) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_13_valid : cap_adv350B1Span8_45_13.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_13) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_14_valid : cap_adv350B1Span8_45_14.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_14) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_45_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_45_15_valid : cap_adv350B1Span8_45_15.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_45_15) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_45 : ChartReplay 64 98 16 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 16913569624077313198587016555143513601078548705398321282954459287193397074556742667964176775470568809901627694326614902015547003994880823195232897159797298558013327439063313450333622872231529196939109786796467245063340380608747232478181077776001907697641702073695147028759989710497118087813474233064251664884746622191154911575773084022899697081475496251171295540954072352870380841838523625091394426463337492621888302272887933531764892735532817248115126429245625298851544350473901996706857579494581699108311743804077903151329789551314625052654030938347923227187641579272163703815887247465375922217907096578005402761087014134475270409993632678535424533591912816381473648989684441267783862869464997689199974331078115402668719524592222053398043455640666033160049367670810358158482159239242165932920429885266500921045129427667858516232862536926394491223732243245736674264385469218376387806342041403439508609113454218600934017071981106312940379970360967719552846683090000295779490891506944972189356864014850204605395039233946890251000891725547786814413028732707367740271558925253738745561561752021379852059633896935723356267003691996545545447301450335652417299327351313826574614003688475822792357444804372770874071611796325732107201397614189159226528921280529061669279487586393697992540893897372242014617663727829568928770158955692229718665165383146585768348934821986161447778229479265736002906247016906986481508410749494271650989485322625040955902017898454402093175197294262220460190755919405122585807015696904456496450734671600297848000326328797127094026104048709237746928750110267223127370625865030697770071237069851918569386995963604488950869027301996680310255468436696746183887908305422406156096216212777635680156426867473754286153181867086463971801086079608485900484795935312536640796341158449329305789185926619129510236062555828223637672837288029994617548723294676764996462992573922951822643526786034400480649472652467872574179369345713038377468937724152582650191022518958876999640460488876929309087835804391067041380284331637404867643038746633723298764054186325374079874867782146534877735175115145342681667914619862227958645648637621996453148219546309068217308514392057875585084479328525122931653648983017757795680364851038927147738258644225313389447562200984428631685931652408545274502891064124705513575983081220218513938719212634082660444484435711048812079428184477433840028570624229016777210428686384593856239717539527836651515640863331830608461831056621558352246286383703846209642959182678814667786021713750802160232531095953620415 j.val
  caps := ![cap_adv350B1Span8_45_0,cap_adv350B1Span8_45_1,cap_adv350B1Span8_45_2,cap_adv350B1Span8_45_3,cap_adv350B1Span8_45_4,cap_adv350B1Span8_45_5,cap_adv350B1Span8_45_6,cap_adv350B1Span8_45_7,cap_adv350B1Span8_45_8,cap_adv350B1Span8_45_9,cap_adv350B1Span8_45_10,cap_adv350B1Span8_45_11,cap_adv350B1Span8_45_12,cap_adv350B1Span8_45_13,cap_adv350B1Span8_45_14,cap_adv350B1Span8_45_15]
  extra := asRow 0 0

private def leaf_adv350B1Span8_45_0 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4124138770721950533433839541361888795316282252765319068435538078042140147616681759935440788337033610758887803617650331749931900193952410484613614849639579584288192183997209443354002828424112471017358629852210735455511124300981504851419817410830466 (-23750238115193659893/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_1 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4068422430983620340181589841208876877829911061603271063360136859492874869475835137809107130432790504097483991056316608936316500758613555415006708026440880053649963725523431252178088857275223218731690511905096205298056139970872557912888371295260806 (-117146884184893252383/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_2 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4109598774547085046271153126209032314846578022280074686134519542310690866413548813147705746454184755932509083751078693958201117353879015829922529710381870295379449035693655623592598022873670246352288519126145224541293977408640877835473913931964546 (-9466602019554507/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_3 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4099775096236913288507995699854806059316527113738683997193917471660648318962440691020518256943740672136145678751420194994518383832559254543147788831170958512243231710805456955698754753798341010461310214042312233982252990212213929767867777011232900 (-590248312738469818713/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_4 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4104430854986152137183047132031077962912870255570547184465071187751550268610469000727957964574364171105906287504519639098833524405258992579170693610996593714555839533442581794419423897857390361619389530235464132432011026791812854349005347535290498 (-945469748296420053/200000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_5 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3734433387300582269237062653969297738950123806377148375611039975558079191694430602509556006996316539753452792785174955438119294709986798120612416449300433260531206431529593618872713602735031979938327394749559529876321455601641924760737445379805312 (-215059892301021081/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_6 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3414507680948184687424684298179779235207424484072243949358042894500390886856840312668771900779964051752170398078667137063965642326612565928053676912705806926565439952891406763173536776072678732255354014800136741244619659804551375401659598586036354 (-78654358972679193/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_7 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3952989698208242224537181257403550126880652912443569357493709372136426863873034235699752060492454831536048608446060299348621602694393800016587804905395674888241345293899553368511577314919973148668231393713652833024260375382149337456558690528989318 (-113823096209600744187/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_8 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4062086072127982160073584753045456011649834197601513091298868597237921720606149340499176067986488056394045637395355466591757179081685579621087995896902855675779396598466064897358122384798410214872795430685438939065608636575055661886258102027174018 (-233928870456148809/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_9 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4073329985418493787429704500485025849559632840938492941292243903717193596417622781105801514144909212660142198488463962076004926143255865165829363329102458388711005446395534792849107536420689152568986466548294081382207325656769673832761489396695560 (-234576389502030902799/50000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_10 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3929996378829956381947265506362861845679112560821152755458217850148929136102315997718093765350133111186630864282404905304956320840334560129613029671794607473717496489107424664997342268613667739211138081397459181216608422863656138443429129841869068 (-57257203436127290361/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_11 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3646198026768764328592712277803591470122179999368503707626262891028395734198416560870254031882697342813666986782304498675199647903410658713581810557440785792839909977889184528825382518516857297329860074873045788298902101990482644149542649459737101 (-228666416834351367/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_12 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 4123941048465856118969560514849643657004752488163271774367963934005745964306029992545312002422170110285644841448857503282223559695459977650912154916972227951852228167324926208152087645483427111459201112328065096431095798637853496541569604355457550 (-59372749850420457/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_13 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3918976625430886887271992498522819875911115993977232688741959214946982151349602679577396696851829813631042739544923917802478545834200592576740165271154649069497768510867630402784215391907501199628495495366866713965325665335807577343665095027212418 (-230456271457599153/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_14 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3233752526189040744057062193225305883774200824582555892703391203629356124885427087243272687697544968274975955285589287015931050297478491583760582847654369420784570317405985623069462648491203500448916037655947370401055742209210396724730595389550727 (-115713426250792257/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_15 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 3955710222049926245827741824155843223447181785443898688428478516878920096186150115190145903107588091675005301774763552724053166981715387493760379459175188688661886216090072121748991744942952629917038288754204421449003565102339663703838201725067397 (-18469322635711880223/3906250000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_16 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 2940489474625935540841052977965728816898273919468736670397566211862940235104944674663357827314270581616149639522446526730326164363486311417894927374616475019998461013880228068129885027612002110459771121315504353919028517699700541722144209948598797 (-1179490187337826716069/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_45_17 : ReplayLeaf 98 16 := (decodeReplayLeaf 16 2404848031514284318683467068618564557678346484760580312697434757979487179617399704541290166685482724890843438682106027036962816200019908865378896781907297653555135951866924133729806647566378338071933908582910138210084246596116866689634185670394381 (-9442296164564699769/2000000000000000000:ℚ) true)

private def tree_adv350B1Span8_45 : ChartTree 98 16 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv350B1Span8_45_0)
                      (.leaf leaf_adv350B1Span8_45_1))
                    (.leaf leaf_adv350B1Span8_45_2))
                  (.leaf leaf_adv350B1Span8_45_3))
                (.leaf leaf_adv350B1Span8_45_4))
              (.leaf leaf_adv350B1Span8_45_5))
            (.leaf leaf_adv350B1Span8_45_6))
          (.leaf leaf_adv350B1Span8_45_7))
        (.leaf leaf_adv350B1Span8_45_8))
      (.split 1 true
        (.leaf leaf_adv350B1Span8_45_9)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_45_10)
          (.leaf leaf_adv350B1Span8_45_11))))
    (.split 1 true
      (.split 2 true
        (.leaf leaf_adv350B1Span8_45_12)
        (.split 1 false
          (.leaf leaf_adv350B1Span8_45_13)
          (.leaf leaf_adv350B1Span8_45_14)))
      (.split 1 false
        (.leaf leaf_adv350B1Span8_45_15)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_45_16)
          (.leaf leaf_adv350B1Span8_45_17))))

private theorem support_adv350B1Span8_45 : ∀ j, ((model_adv350B1Span8_45.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_45_0_valid : leaf_adv350B1Span8_45_0.Valid model_adv350B1Span8_45 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv350B1Span8_45_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_1_valid : leaf_adv350B1Span8_45_1.Valid model_adv350B1Span8_45 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_45_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_2_valid : leaf_adv350B1Span8_45_2.Valid model_adv350B1Span8_45 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_45_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_3_valid : leaf_adv350B1Span8_45_3.Valid model_adv350B1Span8_45 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_45_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_4_valid : leaf_adv350B1Span8_45_4.Valid model_adv350B1Span8_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv350B1Span8_45_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_5_valid : leaf_adv350B1Span8_45_5.Valid model_adv350B1Span8_45 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_45_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_6_valid : leaf_adv350B1Span8_45_6.Valid model_adv350B1Span8_45 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_45_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_7_valid : leaf_adv350B1Span8_45_7.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_45_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_8_valid : leaf_adv350B1Span8_45_8.Valid model_adv350B1Span8_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_45_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_9_valid : leaf_adv350B1Span8_45_9.Valid model_adv350B1Span8_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B1Span8_45_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_10_valid : leaf_adv350B1Span8_45_10.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B1Span8_45_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_11_valid : leaf_adv350B1Span8_45_11.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B1Span8_45_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_12_valid : leaf_adv350B1Span8_45_12.Valid model_adv350B1Span8_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350B1Span8_45_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_13_valid : leaf_adv350B1Span8_45_13.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_adv350B1Span8_45_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_14_valid : leaf_adv350B1Span8_45_14.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_adv350B1Span8_45_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_15_valid : leaf_adv350B1Span8_45_15.Valid model_adv350B1Span8_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv350B1Span8_45_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_16_valid : leaf_adv350B1Span8_45_16.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B1Span8_45_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_45_17_valid : leaf_adv350B1Span8_45_17.Valid model_adv350B1Span8_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B1Span8_45_17 (by decide +kernel)

private theorem valid_adv350B1Span8_45 : tree_adv350B1Span8_45.Valid model_adv350B1Span8_45 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_45_0_valid,leaf_adv350B1Span8_45_1_valid⟩,leaf_adv350B1Span8_45_2_valid⟩,leaf_adv350B1Span8_45_3_valid⟩,leaf_adv350B1Span8_45_4_valid⟩,leaf_adv350B1Span8_45_5_valid⟩,leaf_adv350B1Span8_45_6_valid⟩,leaf_adv350B1Span8_45_7_valid⟩,leaf_adv350B1Span8_45_8_valid⟩,⟨leaf_adv350B1Span8_45_9_valid,⟨leaf_adv350B1Span8_45_10_valid,leaf_adv350B1Span8_45_11_valid⟩⟩⟩,⟨⟨leaf_adv350B1Span8_45_12_valid,⟨leaf_adv350B1Span8_45_13_valid,leaf_adv350B1Span8_45_14_valid⟩⟩,⟨leaf_adv350B1Span8_45_15_valid,⟨leaf_adv350B1Span8_45_16_valid,leaf_adv350B1Span8_45_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_45 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_45.orders model_adv350B1Span8_45.signs := by
    simpa only [model_adv350B1Span8_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_45.orders model_adv350B1Span8_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_45.orders model_adv350B1Span8_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_45.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_45_0_valid
    · exact cap_adv350B1Span8_45_1_valid
    · exact cap_adv350B1Span8_45_2_valid
    · exact cap_adv350B1Span8_45_3_valid
    · exact cap_adv350B1Span8_45_4_valid
    · exact cap_adv350B1Span8_45_5_valid
    · exact cap_adv350B1Span8_45_6_valid
    · exact cap_adv350B1Span8_45_7_valid
    · exact cap_adv350B1Span8_45_8_valid
    · exact cap_adv350B1Span8_45_9_valid
    · exact cap_adv350B1Span8_45_10_valid
    · exact cap_adv350B1Span8_45_11_valid
    · exact cap_adv350B1Span8_45_12_valid
    · exact cap_adv350B1Span8_45_13_valid
    · exact cap_adv350B1Span8_45_14_valid
    · exact cap_adv350B1Span8_45_15_valid
  have hExtra : model_adv350B1Span8_45.extra.eval (chartPoint p X)≤model_adv350B1Span8_45.extra.bound := by
    simp only [model_adv350B1Span8_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_45.signs i (model_adv350B1Span8_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_45 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_45 valid_adv350B1Span8_45
private def model_adv350B1Span8_46 : ChartReplay 64 48 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 1243595517562068893192468526624207082730514250932079343897152782569905728899413119384833821944639496836059680334811073422605126925734172672413386482194322847451805032307325625068582270820077210858228827175156991255089351937848409993125761080853880648687108750636198985607716756119902708744713490603395739057336866123452343168073609856767695049341766047835005213295935709467264205471952191707253728757140138210835035696530589646626595907977760532915649810786438135371451532388854731275676241788208451075199055163942458183833537835742436984495472619481457977735671384807300137702377828290590915684214744425482154432791402158051376278562285505074780245624423980666097408355218618489512028215496485139351190549798718821650858773561524141755759461775170608941698789436472900527199470306414903116729440071496777000144392715565586432401320626117997842470761829651047245020758317903642416352530297335441404868890685854416111391064525612311869321701819670465070402473797872709028473251587453807292174471819536640843486680611214417534792077619074397542253486170076792060286586531306754133242969353016419094467714180898850869759197156202722916264724693242136895900431573077217990152625782528407560835719916924208058365595503924118202058578406068447087523 j.val
  caps := ![cap_adv350B1Span8_45_11,cap_adv350B1Span8_45_6,cap_adv350B1Span8_45_1,cap_adv350B1Span8_45_4,cap_adv350B1Span8_45_7,cap_adv350B1Span8_45_0,cap_adv350B1Span8_45_15,cap_adv350B1Span8_45_10,cap_adv350B1Span8_45_8,cap_adv350B1Span8_45_12,cap_adv350B1Span8_45_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_46_0 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4123325585524315359917516905242420333718870366093536188105549317012035638301061979898097467761392286810404268000999850932830930471256834999732773310519866182419605723493697721844446626577483843954632816278015551728593385774700645098812324901539970 (-94982221433863239/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_1 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4102981160926422547379342981281508392356561893294584663300839836100451738728670459805372462877366873003131114221484897972533210051389871382789886770795118095142537475752680690566664527411441336005200805758448211277373849462389253012219564863307906 (-23628395231730753/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_2 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 3981355092995606197010377482699045928343590927182252577413332336156759373569858437893857551706367360929990065918104837791358481497379050554676926296714134549950887076306163472286908339158044879037478605487894730476365077776537007331782619320983680 (-28659963227337219/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_3 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4083027284017617304999057095399162659752231269490638721294181662334044587390831530543797978672455279177381412292286438519419892178934065661089885736998915084234291992854888169347857458962844759078935190034851220107366708177826506183346210439536768 (-470269678658709951/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_4 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 3656433975908793955581171255280408426609061093526070677284894928695492231417679425046715369502347820530417547697933894422779745253376671336995549535242584094152774029569989693601652657555544994493231568989333192360737976513033993328974506162204800 (-42113606650342131/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_5 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 3878955150710878911254361794590266633603449083284902163788931167077064379506179796888280770561178849519323829194169449278209086670845458499633482983173066441539939654891669337931870631513018973041651338155105751596555579447195857899595975756857478 (-223382660206851069/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_6 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4084174651344838217461015721840580195458522748365289152266242200350614031824331011404559490436110143607492423817872203975201844842695541309581440217249408082525356942701272978479764473490684384902814740129831840365251635057362546100969906603393536 (-94080367707754479/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_7 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4125769438860897566869277103780962274772111201966280943646307040562685267650567705224626817492540813947401943360904814989795410309155175802899877410869230606015317017449787482119433153699494380969677213392219131245568650331034600775041119402401924 (-237596290039421313/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_46_8 : ReplayLeaf 48 11 := (decodeReplayLeaf 16 4003046248133488785348845568107320251672705271041605924954561742981368173519828766759913487678203351097572520717635363139760457021441056013694551844639881120131801424364101763736115070494522988799548796108616540136536588532551577260906731520090240 (-461057740591308051/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_46 : ChartTree 48 11 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 1 true
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_adv350B1Span8_46_0)
                  (.leaf leaf_adv350B1Span8_46_1))
                (.leaf leaf_adv350B1Span8_46_2))
              (.leaf leaf_adv350B1Span8_46_3))
            (.leaf leaf_adv350B1Span8_46_4))
          (.leaf leaf_adv350B1Span8_46_5))
        (.leaf leaf_adv350B1Span8_46_6))
      (.leaf leaf_adv350B1Span8_46_7))
    (.leaf leaf_adv350B1Span8_46_8)

private theorem support_adv350B1Span8_46 : ∀ j, ((model_adv350B1Span8_46.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_46_0_valid : leaf_adv350B1Span8_46_0.Valid model_adv350B1Span8_46 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_46_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_1_valid : leaf_adv350B1Span8_46_1.Valid model_adv350B1Span8_46 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_46_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_2_valid : leaf_adv350B1Span8_46_2.Valid model_adv350B1Span8_46 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_46_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_3_valid : leaf_adv350B1Span8_46_3.Valid model_adv350B1Span8_46 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_46_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_4_valid : leaf_adv350B1Span8_46_4.Valid model_adv350B1Span8_46 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_46_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_5_valid : leaf_adv350B1Span8_46_5.Valid model_adv350B1Span8_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_46_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_6_valid : leaf_adv350B1Span8_46_6.Valid model_adv350B1Span8_46 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_46_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_7_valid : leaf_adv350B1Span8_46_7.Valid model_adv350B1Span8_46 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_46_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_46_8_valid : leaf_adv350B1Span8_46_8.Valid model_adv350B1Span8_46 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_46) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_46_8 (by decide +kernel)

private theorem valid_adv350B1Span8_46 : tree_adv350B1Span8_46.Valid model_adv350B1Span8_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_46_0_valid,leaf_adv350B1Span8_46_1_valid⟩,leaf_adv350B1Span8_46_2_valid⟩,leaf_adv350B1Span8_46_3_valid⟩,leaf_adv350B1Span8_46_4_valid⟩,leaf_adv350B1Span8_46_5_valid⟩,leaf_adv350B1Span8_46_6_valid⟩,leaf_adv350B1Span8_46_7_valid⟩,leaf_adv350B1Span8_46_8_valid⟩

theorem middlePrimal_replay_adv350B1Span8_46 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_46.orders model_adv350B1Span8_46.signs := by
    simpa only [model_adv350B1Span8_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_46.orders model_adv350B1Span8_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_46.orders model_adv350B1Span8_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_46.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_45_11_valid
    · exact cap_adv350B1Span8_45_6_valid
    · exact cap_adv350B1Span8_45_1_valid
    · exact cap_adv350B1Span8_45_4_valid
    · exact cap_adv350B1Span8_45_7_valid
    · exact cap_adv350B1Span8_45_0_valid
    · exact cap_adv350B1Span8_45_15_valid
    · exact cap_adv350B1Span8_45_10_valid
    · exact cap_adv350B1Span8_45_8_valid
    · exact cap_adv350B1Span8_45_12_valid
    · exact cap_adv350B1Span8_45_9_valid
  have hExtra : model_adv350B1Span8_46.extra.eval (chartPoint p X)≤model_adv350B1Span8_46.extra.bound := by
    simp only [model_adv350B1Span8_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_46.signs i (model_adv350B1Span8_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_46 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_46 valid_adv350B1Span8_46
private def model_adv350B1Span8_47 : ChartReplay 64 53 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 4631868659638463534317799090203272827686667886730424900850432962745068101663242795217364205465884540824742435590878790476220767028593391004698226954742796459325469139533802063222975615339616789240668894891696758160173144433896106782103490103739400535273089765672344419932340836108393414431397777373030939679567914894107614964810065819244585082927921291040848014982201130167040535782203523789978007205976835759246535944072923358008064508595670588525759024196693557050859080382252156779440162105375017010220893969184115059283398147316268599290465230735645437444381383291256116011126877705750516998192361039363833504742825802355231994091832596143184194513041178033427577355370765593904483175139986698843950149140416291442712102624688565926565942371600452740715162711991353503715250097623587030242546901821727368172013115528390326044782546042577774788355383924066278581291693513768511964456038713796583111024166962576605973889782605553840006368659807239303534373052828364985762127799913785182124969748931416427582072876025001009289299902579046086008429212903911128794366336540186167027265770692027871574257713553611296363145390075293067334552425715070712815222936051041655940189941032761736830325626182154145776176103176105566526800213586740196643481309464537892049013418420321325044924667607765237475324588627488378664031664704984415797293272387609176031170520340440110913280 j.val
  caps := ![cap_adv350B1Span8_45_0,cap_adv350B1Span8_45_11,cap_adv350B1Span8_45_10,cap_adv350B1Span8_45_8,cap_adv350B1Span8_45_15,cap_adv350B1Span8_45_14,cap_adv350B1Span8_45_13,cap_adv350B1Span8_45_9]
  extra := asRow 0 0

private def leaf_adv350B1Span8_47_0 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 4121344455923671226140747132316549946593178455066558902205291612401413158230977996610576759182272286295597542817330739257087996327593136685063649799122599950899640226260357053450039067748434157673821229892323500137845284733730448463116600821522562 (-11867073109752861/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_1 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3986338756563967509303188815969900612405486267376569284227291212470593761600361218378828029043826522271793875415742007102287855374580195121368779864581096157983018335764343733016835879854059960488645152812050877769021651202918343827051887782269058 (-45913341675835899/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_2 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 4042360105868738391384364717666727849850194536491199063103237326593503463041962061821747860164459630042340396588285344601030698724224274182030355261236481116190660106223532023590172399246620877614887695764478222803918290155939697599499919202795649 (-58198220617565751/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_3 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 4025145793108455547507387177155945224725607346205482972574679716022746421282652524842292122869468598386267210560540832780694415877826687035276242814941113015810694037838615917439238972306575133746482586443955900387948992847926120349733230577684609 (-23648359695651416253/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_4 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3114501703977555233292054933379631061860920848275115211038538764654580704671742560813746645623273161480310032249305964915608744704466142330435760514030589840978676862932065993633781631416465263216444376852442655987491889006521673973751979073937537 (-23291745617870629071/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_5 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 4094814353968164611733327514380738055228054826989876262576848615972010454070605342714648783025241791286093369391014816688621662260460679118837826551894432391344207172883050605414685394984527863032169464852715696145079179519201973784804506646921344 (-73691761597170782559/15625000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_6 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3732711606995673633261676430211594257040501043058769132310788728381067238943392209315408374598409112976544663473116452208705186481850266156495157206014297543205231849740620413891991550299655208787931961493247112390453223021442125734875452317729027 (-93900069563811765537/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_7 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 2919153052646494569786928404343314609173925171726469062681629159742682295645858494726711288633141083420404985949327952535152851675763236660920658240156930556114678912018189635788488479282958336464411811918513012621379759715454441058884911299133702 (-2374070054635921853223/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_8 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 2213435488265408537626696520857937230565674095683729035221249826619440343892380686636740366976190076137124851960772986082474293528718836030369037963397493929157271028525631000514513130243157785804700017964188031175787639234849564899921934022828294 (-9470788747016005521/2000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_9 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3999855525086561671992183700198478474566292959159369500449066952817768125971401305490173946823159780066411197562700558787239812762617759813258282576529419803640432597743916947628290133061562487756070689070596349551532758701305263643972515331170435 (-461344760322576597/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_10 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3820600543340158791263880605596761181189247308534757127508984867517334482824683875696253445844003382112269772182982347035145142175640161255568300212664431507920370931841787597170029138865483077786511163485334955445488682207072349785562100448870529 (-44004422971826877/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_47_11 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 2041226540066980179804751125504954947744584967694133297942761208389385298132830698068696308108030962465023178829496778978213740490039116755167466899918652247671058173581224991290121679428687179474427791054641286645293700883492241011570364770222342 (-148526912488547810091/31250000000000000000:ℚ) true)

private def tree_adv350B1Span8_47 : ChartTree 53 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv350B1Span8_47_0)
            (.leaf leaf_adv350B1Span8_47_1))
          (.leaf leaf_adv350B1Span8_47_2))
        (.split 2 false
          (.leaf leaf_adv350B1Span8_47_3)
          (.leaf leaf_adv350B1Span8_47_4)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B1Span8_47_5)
          (.leaf leaf_adv350B1Span8_47_6))
        (.split 2 false
          (.leaf leaf_adv350B1Span8_47_7)
          (.leaf leaf_adv350B1Span8_47_8))))
    (.split 0 true
      (.leaf leaf_adv350B1Span8_47_9)
      (.split 0 false
        (.leaf leaf_adv350B1Span8_47_10)
        (.leaf leaf_adv350B1Span8_47_11)))

private theorem support_adv350B1Span8_47 : ∀ j, ((model_adv350B1Span8_47.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_47_0_valid : leaf_adv350B1Span8_47_0.Valid model_adv350B1Span8_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_adv350B1Span8_47_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_1_valid : leaf_adv350B1Span8_47_1.Valid model_adv350B1Span8_47 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_47_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_2_valid : leaf_adv350B1Span8_47_2.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_47_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_3_valid : leaf_adv350B1Span8_47_3.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv350B1Span8_47_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_4_valid : leaf_adv350B1Span8_47_4.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350B1Span8_47_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_5_valid : leaf_adv350B1Span8_47_5.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv350B1Span8_47_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_6_valid : leaf_adv350B1Span8_47_6.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv350B1Span8_47_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_7_valid : leaf_adv350B1Span8_47_7.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B1Span8_47_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_8_valid : leaf_adv350B1Span8_47_8.Valid model_adv350B1Span8_47 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B1Span8_47_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_9_valid : leaf_adv350B1Span8_47_9.Valid model_adv350B1Span8_47 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false) leaf_adv350B1Span8_47_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_10_valid : leaf_adv350B1Span8_47_10.Valid model_adv350B1Span8_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_adv350B1Span8_47_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_47_11_valid : leaf_adv350B1Span8_47_11.Valid model_adv350B1Span8_47 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_47) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true).bisect 0 false true) leaf_adv350B1Span8_47_11 (by decide +kernel)

private theorem valid_adv350B1Span8_47 : tree_adv350B1Span8_47.Valid model_adv350B1Span8_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B1Span8_47_0_valid,leaf_adv350B1Span8_47_1_valid⟩,leaf_adv350B1Span8_47_2_valid⟩,⟨leaf_adv350B1Span8_47_3_valid,leaf_adv350B1Span8_47_4_valid⟩⟩,⟨⟨leaf_adv350B1Span8_47_5_valid,leaf_adv350B1Span8_47_6_valid⟩,⟨leaf_adv350B1Span8_47_7_valid,leaf_adv350B1Span8_47_8_valid⟩⟩⟩,⟨leaf_adv350B1Span8_47_9_valid,⟨leaf_adv350B1Span8_47_10_valid,leaf_adv350B1Span8_47_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_47 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_47.orders model_adv350B1Span8_47.signs := by
    simpa only [model_adv350B1Span8_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_47.orders model_adv350B1Span8_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_47.orders model_adv350B1Span8_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_47.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_45_0_valid
    · exact cap_adv350B1Span8_45_11_valid
    · exact cap_adv350B1Span8_45_10_valid
    · exact cap_adv350B1Span8_45_8_valid
    · exact cap_adv350B1Span8_45_15_valid
    · exact cap_adv350B1Span8_45_14_valid
    · exact cap_adv350B1Span8_45_13_valid
    · exact cap_adv350B1Span8_45_9_valid
  have hExtra : model_adv350B1Span8_47.extra.eval (chartPoint p X)≤model_adv350B1Span8_47.extra.bound := by
    simp only [model_adv350B1Span8_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_47.signs i (model_adv350B1Span8_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_47 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_47 valid_adv350B1Span8_47
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_45 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_46 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_47 p ha hb X h

#print axioms solution
