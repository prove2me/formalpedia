-- Prove2me | solution 1 for Hlawka330.advB1Span5p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:04:25.771191+00:00
-- url     : https://prove2.me/submissions/1d02cc67-8a33-4a32-8394-9c3a6d0d0dee

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span5N128 : supportGridAdverse375BLower330B1Span5N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_adv330B1Span5p12_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(691017/12500000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_0_valid : cap_adv330B1Span5p12_0_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_1_valid : cap_adv330B1Span5p12_0_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4889235043549/5000000000000:ℚ),(4979367/50000000:ℚ),(21809/2000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_2_valid : cap_adv330B1Span5p12_0_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_2) (p:=(27/8:ℚ)) (caps:=![⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(691017/12500000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_3_valid : cap_adv330B1Span5p12_0_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9778470079123/10000000000000:ℚ),(5493873/100000000:ℚ),(4979367/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_4_valid : cap_adv330B1Span5p12_0_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2068233749911/2500000000000:ℚ),(10017359/25000000:ℚ),(162373/3125000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_5_valid : cap_adv330B1Span5p12_0_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_5) (p:=(27/8:ℚ)) (caps:=![⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1654586996821/2000000000000:ℚ),(4351861/20000000:ℚ),(10017359/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_6_valid : cap_adv330B1Span5p12_0_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(11399393/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_7_valid : cap_adv330B1Span5p12_0_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_8_valid : cap_adv330B1Span5p12_0_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_8) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2068233749911/2500000000000:ℚ),(162373/3125000:ℚ),(10017359/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_9_valid : cap_adv330B1Span5p12_0_9.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_9) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(691017/12500000:ℚ),(11399393/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_10_valid : cap_adv330B1Span5p12_0_10.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_10) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p12_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1654586996821/2000000000000:ℚ),(10017359/25000000:ℚ),(4351861/20000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p12_0_11_valid : cap_adv330B1Span5p12_0_11.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p12_0_11) (p:=(27/8:ℚ)) (caps:=![⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span5p12_0 : ChartReplay 128 72 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span5N128 (by decide) (17/12:ℚ) 1925998164751816328052639851652789310762725792196892709441465641362339541029017583769193603335846085516777159273389098691488090460119494473237970128410040520500263619315714007774363479475616922017691503064248800688060795123004282007560322666246558634237581568202946269962342040637189851610878217699886247630336231622979672159078559958175547641302409478519928364670145337768630833336976175778131569928202623283621513532292205575600984480590939675594589245706701249998558153248167767750050477880522103224132643988024061683580470595625868083436038908605681293889275286339059136226860088861911877059926446681031622346241314665822567708933562968919568178977978813852169087961335907935774547931299420292389083624492792232029330230147598266392729476739113965613609781560536559766814639198482031947658271946542087123270984596555213359304346351640275461434227145969187744321669210118192550116802432765993945517366348242563098006613589526623062852220009633679454794673205331359424034978444772682251321640336133840726044247258490213936889729835104383815936033279561518921094608545998161811314298178593861254530550147932545249115000879911858867856075296593777791697828340174257935824803364703384189298135226898956851152604144461810955993000266297047694918345178241517046835474366632377575265184934136437146115256289912171067877735521910307919267091763481310249152899427819714596267223049013715389157027180972763446522396096712791373131781442907121893058927165367049152382807527426404828218137285407248438066016694380409924867983755267001810801073784206130241800360024016675944892702383096788138224517934766788202015550406221280227187310820753929566290514713476597764461485144270209908661542385443284287170882479344539258988347438843834906520540684059224102928478666834658955995976410935977498650168737963653984206634841961208553726496994804896755889971989944134322858785759588 j.val
  caps := ![cap_adv330B1Span5p12_0_0,cap_adv330B1Span5p12_0_1,cap_adv330B1Span5p12_0_2,cap_adv330B1Span5p12_0_3,cap_adv330B1Span5p12_0_4,cap_adv330B1Span5p12_0_5,cap_adv330B1Span5p12_0_6,cap_adv330B1Span5p12_0_7,cap_adv330B1Span5p12_0_8,cap_adv330B1Span5p12_0_9,cap_adv330B1Span5p12_0_10,cap_adv330B1Span5p12_0_11]
  extra := asRow 0 0

private def leaf_adv330B1Span5p12_0_0 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3783072775783390981287145358710753205055758312570168998785248041477716522259715118644409602879897397975719555578061512397433913715502061803196588504565218952918456915496541923855418454509845484332490068805332764087353144707089178542719662267023490 (-218950262086695280923227/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_1 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3759222850972863104630025691510527570473106496423110485051306368089286483342822971491505056071778596292483458593221694894867339235217627429946030656460253650762483869612360077163618517132135547326630085396070133305791862352950739009701356958814338 (-217569914315013320327363/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_2 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3750284091109342128436080955596591316651792439786135810691114284049946373588993842351482501268973489725017344030102289306775093709480704743695880092098036312033714143823426775945625381688382223387793057799646922585220556676342359110367056551293058 (-434105144971876454631499/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_3 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3666795080554097326512973176696707976809195475090747594374184730012740655444101051468364604172182697588274999981505996440210611114237119228752331360452218831474299118952875662830425556345962642729515380874597218236579099790813813319143397070868610 (-212220537521154274041161/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_4 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3754751817060960304201505027448264127688174378753017703178977119345009999202593767147992612652155449865420615428351401952735547954689422742487800007172101480953190976313730606928314807433928516937772450242926926130031937457314840181297853226131586 (-108655578772077361378381/25125000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_5 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3669963377193107625719050632030990087374161190331977918333107530571833430909873450410782472232858641194086695118122042301621676188919478199388804248164069196525229546797866001000061351900777643010920179590234193045854442308335085396590687040139394 (-212403907389150761088623/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_6 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3594920500888222006181679409231987519547678166467105193792666174083312135578957807573594991023723102865052511615901292566823795960861937887133113195605365948972033773290702233780905580357108989373417426285910768816237947877867823516650989244018818 (-416121401518946857065601/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_7 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3723147304028168899240607497074158366517062448387115968668684786140927865065153368920718172169959892789501418255914653713378684129844215500934270160804993958018981593855983322147748305078547903293412989874995826961807478737534300856332421431685250 (-215481997629066541863623/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_8 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3688947448705898500751889659439657228715466174563387502276459726637004388347802922926848102720856148767241792059917173035609090504793599663486790281555642960876730620580396140390760320300697710437488375715870870070687303196250594302763940820521090 (-213502638930725894313623/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_9 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3638636680730398891293529685880516070894281197365944544222928442905484365524551888899493247583181737155534758633666949928163082476702990210456858813282020280102183423214757095566374395486918692823704509392274399422467099698073451728572708034363522 (-210590839559006399140601/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_10 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3759526974943637464838642139805035949792497654394412254533739136996777912373554093853811880845956849822530855645149260825313356620413304212864463908611703700423340129803929663255263543739253252824345663194190805325088995048254879128780385816457346 (-87035007568155773674421/20100000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_11 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3701174737843672396288365745462495621860912291758091882118215339188891166829698707950333643461966557172356450291454079306750119129264376517945550168576754089283442062472562818481372814200869141746554807937675497802370395590999829072968055370088578 (-342736487224514257787/80400000000000000000:ℚ) true)
private def leaf_adv330B1Span5p12_0_12 : ReplayLeaf 72 12 := (decodeReplayLeaf 16 3571450809181956116923031635394999165918115811814341228201802311892504282262660922059356210433478393821620641369738701112072545081024173674226226191117663290853572104851597843436640031345411535130713817215542156461547553654488277742824212084908162 (-82680945052380240244421/20100000000000000000000:ℚ) true)

private def tree_adv330B1Span5p12_0 : ChartTree 72 12 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_adv330B1Span5p12_0_0)
                      (.leaf leaf_adv330B1Span5p12_0_1))
                    (.leaf leaf_adv330B1Span5p12_0_2))
                  (.leaf leaf_adv330B1Span5p12_0_3))
                (.leaf leaf_adv330B1Span5p12_0_4))
              (.leaf leaf_adv330B1Span5p12_0_5))
            (.leaf leaf_adv330B1Span5p12_0_6))
          (.leaf leaf_adv330B1Span5p12_0_7))
        (.leaf leaf_adv330B1Span5p12_0_8))
      (.leaf leaf_adv330B1Span5p12_0_9))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B1Span5p12_0_10)
        (.leaf leaf_adv330B1Span5p12_0_11))
      (.leaf leaf_adv330B1Span5p12_0_12))

private theorem support_adv330B1Span5p12_0 : ∀ j, ((model_adv330B1Span5p12_0.support j).witness).Valid supportGridAdverse375BLower330B1Span5N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span5p12_0_0_valid : leaf_adv330B1Span5p12_0_0.Valid model_adv330B1Span5p12_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B1Span5p12_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_1_valid : leaf_adv330B1Span5p12_0_1.Valid model_adv330B1Span5p12_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B1Span5p12_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_2_valid : leaf_adv330B1Span5p12_0_2.Valid model_adv330B1Span5p12_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B1Span5p12_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_3_valid : leaf_adv330B1Span5p12_0_3.Valid model_adv330B1Span5p12_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span5p12_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_4_valid : leaf_adv330B1Span5p12_0_4.Valid model_adv330B1Span5p12_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span5p12_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_5_valid : leaf_adv330B1Span5p12_0_5.Valid model_adv330B1Span5p12_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span5p12_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_6_valid : leaf_adv330B1Span5p12_0_6.Valid model_adv330B1Span5p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B1Span5p12_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_7_valid : leaf_adv330B1Span5p12_0_7.Valid model_adv330B1Span5p12_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B1Span5p12_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_8_valid : leaf_adv330B1Span5p12_0_8.Valid model_adv330B1Span5p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B1Span5p12_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_9_valid : leaf_adv330B1Span5p12_0_9.Valid model_adv330B1Span5p12_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span5p12_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_10_valid : leaf_adv330B1Span5p12_0_10.Valid model_adv330B1Span5p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv330B1Span5p12_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_11_valid : leaf_adv330B1Span5p12_0_11.Valid model_adv330B1Span5p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv330B1Span5p12_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span5p12_0_12_valid : leaf_adv330B1Span5p12_0_12.Valid model_adv330B1Span5p12_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p12_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv330B1Span5p12_0_12 (by decide +kernel)

private theorem valid_adv330B1Span5p12_0 : tree_adv330B1Span5p12_0.Valid model_adv330B1Span5p12_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span5p12_0_0_valid,leaf_adv330B1Span5p12_0_1_valid⟩,leaf_adv330B1Span5p12_0_2_valid⟩,leaf_adv330B1Span5p12_0_3_valid⟩,leaf_adv330B1Span5p12_0_4_valid⟩,leaf_adv330B1Span5p12_0_5_valid⟩,leaf_adv330B1Span5p12_0_6_valid⟩,leaf_adv330B1Span5p12_0_7_valid⟩,leaf_adv330B1Span5p12_0_8_valid⟩,leaf_adv330B1Span5p12_0_9_valid⟩,⟨⟨leaf_adv330B1Span5p12_0_10_valid,leaf_adv330B1Span5p12_0_11_valid⟩,leaf_adv330B1Span5p12_0_12_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span5p12_0 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span5p12_0.orders model_adv330B1Span5p12_0.signs := by
    simpa only [model_adv330B1Span5p12_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span5p12_0.orders model_adv330B1Span5p12_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span5p12_0.orders model_adv330B1Span5p12_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span5p12_0.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span5p12_0_0_valid
    · exact cap_adv330B1Span5p12_0_1_valid
    · exact cap_adv330B1Span5p12_0_2_valid
    · exact cap_adv330B1Span5p12_0_3_valid
    · exact cap_adv330B1Span5p12_0_4_valid
    · exact cap_adv330B1Span5p12_0_5_valid
    · exact cap_adv330B1Span5p12_0_6_valid
    · exact cap_adv330B1Span5p12_0_7_valid
    · exact cap_adv330B1Span5p12_0_8_valid
    · exact cap_adv330B1Span5p12_0_9_valid
    · exact cap_adv330B1Span5p12_0_10_valid
    · exact cap_adv330B1Span5p12_0_11_valid
  have hExtra : model_adv330B1Span5p12_0.extra.eval (chartPoint p X)≤model_adv330B1Span5p12_0.extra.bound := by
    simp only [model_adv330B1Span5p12_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span5p12_0.signs i (model_adv330B1Span5p12_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span5p12_0 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span5N128,support_adv330B1Span5p12_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span5p12_0 valid_adv330B1Span5p12_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span5p12_0 p ha hb X h

#print axioms solution
