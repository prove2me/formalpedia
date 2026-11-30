-- Prove2me | solution 1 for Hlawka330.advB1Span2p101
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:14:11.44631+00:00
-- url     : https://prove2.me/submissions/3ae37cd2-ea56-4381-8526-e02017470d71

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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
private def cap_adv330B1Span2p101_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_0_valid : cap_adv330B1Span2p101_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_1_valid : cap_adv330B1Span2p101_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_2_valid : cap_adv330B1Span2p101_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_3_valid : cap_adv330B1Span2p101_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_4_valid : cap_adv330B1Span2p101_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_5_valid : cap_adv330B1Span2p101_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_6_valid : cap_adv330B1Span2p101_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_7_valid : cap_adv330B1Span2p101_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_8_valid : cap_adv330B1Span2p101_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_9_valid : cap_adv330B1Span2p101_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_10_valid : cap_adv330B1Span2p101_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_11 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_11_valid : cap_adv330B1Span2p101_0_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_11) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_12_valid : cap_adv330B1Span2p101_0_12.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_12) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_13 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_13_valid : cap_adv330B1Span2p101_0_13.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_13) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_14_valid : cap_adv330B1Span2p101_0_14.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_14) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_15 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_15_valid : cap_adv330B1Span2p101_0_15.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_15) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_16_valid : cap_adv330B1Span2p101_0_16.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_16) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_17 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_17_valid : cap_adv330B1Span2p101_0_17.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_17) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_0_18 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_0_18_valid : cap_adv330B1Span2p101_0_18.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_0_18) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p101_0 : ChartReplay 128 75 19 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 921847856250878383178497588254639207402972952755511681194395473209196619286620605322527608896148597075367251042887560933257721464406596771618075466905652348131902102619049011761602501760700911291719341456121644381105625107891493196490463279684562534774027757758107373639018008569648328850554524211830713944629877124870340613942389861462746430194575646233640230590096433447863236193559131450030086429244847395776564674170081854291796868092206943446538127939620061852551869278047302486674169730576681102595586246886776025043072631857051552211693451461650781168439141869531558568468337183078411797556195632080047415297587164208492997347293070770033063683307539415237489030141838556985447592555740783867865879469315302573843141315749230158982721435371505185237865693824848367477446851355613783864910077593971311757143575336298710160762330870891697078347994629036265789060041093940488391985605549249598144598306866107005674752198908829003216441462120034399359549097508206636602823768586087623372120617230189866403388512269826589639862556700657112383448879606414684822593779249442884420459152464767759890336584897025781653851595959270213882642922711759356718472886459292722496164196516046517002719221239474872015356294094946694104889699049321009532787133385077702405603241107091226583262863100107991971679981982133709403341064708834003405119937459752502311044105779545902811414162858068550991149911251922369526442734323859955404237161992668126947613034922779557923042120915387402009352530374378895887267264556691025638974702380876758179886624624663848529407040738235755595887062177554338231634644118959668996427385101161275176856592514258865193289702413061676730662634761184258784628248582464134142825719325068298128532376853573964359386167927248719869536768465880386479492769990369294719650777108525474426896488279402595610653394368993696865780418536902395638796971029753647073373371383618980717100022801956913661806875677116156351296879283554977 j.val
  caps := ![cap_adv330B1Span2p101_0_0,cap_adv330B1Span2p101_0_1,cap_adv330B1Span2p101_0_2,cap_adv330B1Span2p101_0_3,cap_adv330B1Span2p101_0_4,cap_adv330B1Span2p101_0_5,cap_adv330B1Span2p101_0_6,cap_adv330B1Span2p101_0_7,cap_adv330B1Span2p101_0_8,cap_adv330B1Span2p101_0_9,cap_adv330B1Span2p101_0_10,cap_adv330B1Span2p101_0_11,cap_adv330B1Span2p101_0_12,cap_adv330B1Span2p101_0_13,cap_adv330B1Span2p101_0_14,cap_adv330B1Span2p101_0_15,cap_adv330B1Span2p101_0_16,cap_adv330B1Span2p101_0_17,cap_adv330B1Span2p101_0_18]
  extra := asRow 0 0

private def leaf_adv330B1Span2p101_0_0 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3737272841430940511822764108555285472189614694760197360390078644068011797186514568920822544441788772566620052369761234233683351660656828957003005902533997757654910144412438692535386867703910343827187618066301146504822350528201374074602266608619648 (-538058531585821617/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_1 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3735826507425358174411104270694499760093451090001011283004479767509535024225899890874594025460722971276085601499089799319017783053835135298700159278047910806110941615581743772936117074998579434900055819145442124823258680548815300208153097099169920 (-67231286705397741/15625000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_2 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3732970253024261640477833526847225287418660789091299757216107282591154142963076539040820822527090424888259966646507805880858814752292435302082444460693604812675119923059612440051924468593786965193205849957205488741021383643781486332412274248065154 (-1074878151909030759/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_3 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3701964116146027827467549750428827202706137772791697134865020477938264595967499338883696502894655218218675416732583570580786276084644342768352520526587136347298537709505234332932787943542892613785891457892871102920672356833649641256255471642505346 (-532975101307036743/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_4 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3734781191975278884369229101365398806572102496200192873946104467718731448333704760864157277145048314048892014359106445108073913363518466489042249664814496590219301365127741698184067702177070523340707139261218038219425537986732698027083846781165696 (-1075399593656228409/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_5 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3703957383616693421197588688009566203933751410440414054215352734013197483296328986151125022762449988782095753706130992654175633087736568145358392534608227898580179063547620911615808725378288496084121262038161828389524907106809630952583359017476224 (-133315516837333149/31250000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_6 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3726088497472490707062258672885085768296233102365823345688398818381188092648489172669009357676583474008262505307748164265251988870703549330597545986205757089733887480188042865359045725657964454014623484220197504097433906398200532698074793128763648 (-1072896604620858749379/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_7 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3629812918068914269278860768899267892665112530068623120996881628720088046508851141392169613983108307661108144172311450741451776632718342414305831144788235539627103464947653732224166430984078589905491631325230257081434764026262601892371161422172290 (-65323427652927351/15625000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_8 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3723424391284172092669841209695220112880364800696840561651505367018304233433145045771162134195655621758504323482066466139970344623179111202800543372837980623145386955996841562291861977104524741074301705570585051104406087323322595100122478796488832 (-1072129512008652687/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_9 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 2998340490625384733136790715272861469802179259617992412807762262633661179962996465108365325005661145982295026937591828270223298058219033983427128097054022764813150579952698031266259855074668084196307642134132857627038192545688669662623912976089218 (-172669508136712839/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_10 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3318959410009488187385453010247020164375095600438088433658834698083258483345592325066073037117838752223375073572842051754556185546296149753192804389374615376874463303768843249243321682587055910865887325233031405090568877007431868541391503962103936 (-955667124309616359/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_11 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3694873724673915007554909316882237350357580482093706479046738836443128608640236818342316627749740112114544315430789820443330084023335914396203837258442895194922959233698971480702617840990600431439287336816740768086590465261118181832317211538620928 (-8511268641115779/2000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_12 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3655579740747306890849646556265778215000771368944644406293654327105125754773329118185519998877968332757340964755596962646256359815325855890613658940039797454459374402303292426254923269535238250437107133628823342475582320087723137109406066132045958 (-526297091100289058931/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_13 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3718562054322171171222767622752535125381577769006468731161713470049150567339222970072122629828137273750230131059240862492086155854547873563114166438403694371378904753029346451770182836825014575108297373400386685480838985894672240724118148903907460 (-16730147402714883/3906250000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_14 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3332819607322307494947490304604281589132863323898724323422272054090989429078276583269811652192798813337868223905268293041133127595637670770758360748854653923926121389082821561647404049714360918589212476713988531418525011741121379162371044596515343 (-13261919068241850417/3125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_0_15 : ReplayLeaf 75 19 := (decodeReplayLeaf 16 3732238907285018261050217198578871859788905474418385815986837412402773073972820303972709073686947725549205674587448069714351638012129492068084840336705006259689268551642796868789113836058217333918711506410866308103961461280545914480914489572253824 (-537333783397590819/125000000000000000:ℚ) true)

private def tree_adv330B1Span2p101_0 : ChartTree 75 19 :=
  .split 2 true
    (.split 1 false
      (.split 1 true
        (.split 2 false
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.split 1 true
                      (.split 1 false
                        (.split 2 true
                          (.split 1 true
                            (.split 2 false
                              (.leaf leaf_adv330B1Span2p101_0_0)
                              (.leaf leaf_adv330B1Span2p101_0_1))
                            (.leaf leaf_adv330B1Span2p101_0_2))
                          (.leaf leaf_adv330B1Span2p101_0_3))
                        (.leaf leaf_adv330B1Span2p101_0_4))
                      (.leaf leaf_adv330B1Span2p101_0_5))
                    (.leaf leaf_adv330B1Span2p101_0_6))
                  (.leaf leaf_adv330B1Span2p101_0_7))
                (.leaf leaf_adv330B1Span2p101_0_8))
              (.leaf leaf_adv330B1Span2p101_0_9))
            (.leaf leaf_adv330B1Span2p101_0_10))
          (.leaf leaf_adv330B1Span2p101_0_11))
        (.leaf leaf_adv330B1Span2p101_0_12))
      (.split 2 false
        (.leaf leaf_adv330B1Span2p101_0_13)
        (.leaf leaf_adv330B1Span2p101_0_14)))
    (.leaf leaf_adv330B1Span2p101_0_15)

private theorem support_adv330B1Span2p101_0 : ∀ j, ((model_adv330B1Span2p101_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p101_0_0_valid : leaf_adv330B1Span2p101_0_0.Valid model_adv330B1Span2p101_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv330B1Span2p101_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_1_valid : leaf_adv330B1Span2p101_0_1.Valid model_adv330B1Span2p101_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B1Span2p101_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_2_valid : leaf_adv330B1Span2p101_0_2.Valid model_adv330B1Span2p101_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span2p101_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_3_valid : leaf_adv330B1Span2p101_0_3.Valid model_adv330B1Span2p101_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span2p101_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_4_valid : leaf_adv330B1Span2p101_0_4.Valid model_adv330B1Span2p101_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B1Span2p101_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_5_valid : leaf_adv330B1Span2p101_0_5.Valid model_adv330B1Span2p101_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span2p101_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_6_valid : leaf_adv330B1Span2p101_0_6.Valid model_adv330B1Span2p101_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span2p101_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_7_valid : leaf_adv330B1Span2p101_0_7.Valid model_adv330B1Span2p101_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B1Span2p101_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_8_valid : leaf_adv330B1Span2p101_0_8.Valid model_adv330B1Span2p101_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B1Span2p101_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_9_valid : leaf_adv330B1Span2p101_0_9.Valid model_adv330B1Span2p101_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B1Span2p101_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_10_valid : leaf_adv330B1Span2p101_0_10.Valid model_adv330B1Span2p101_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B1Span2p101_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_11_valid : leaf_adv330B1Span2p101_0_11.Valid model_adv330B1Span2p101_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_adv330B1Span2p101_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_12_valid : leaf_adv330B1Span2p101_0_12.Valid model_adv330B1Span2p101_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p101_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_13_valid : leaf_adv330B1Span2p101_0_13.Valid model_adv330B1Span2p101_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span2p101_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_14_valid : leaf_adv330B1Span2p101_0_14.Valid model_adv330B1Span2p101_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span2p101_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_0_15_valid : leaf_adv330B1Span2p101_0_15.Valid model_adv330B1Span2p101_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B1Span2p101_0_15 (by decide +kernel)

private theorem valid_adv330B1Span2p101_0 : tree_adv330B1Span2p101_0.Valid model_adv330B1Span2p101_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span2p101_0_0_valid,leaf_adv330B1Span2p101_0_1_valid⟩,leaf_adv330B1Span2p101_0_2_valid⟩,leaf_adv330B1Span2p101_0_3_valid⟩,leaf_adv330B1Span2p101_0_4_valid⟩,leaf_adv330B1Span2p101_0_5_valid⟩,leaf_adv330B1Span2p101_0_6_valid⟩,leaf_adv330B1Span2p101_0_7_valid⟩,leaf_adv330B1Span2p101_0_8_valid⟩,leaf_adv330B1Span2p101_0_9_valid⟩,leaf_adv330B1Span2p101_0_10_valid⟩,leaf_adv330B1Span2p101_0_11_valid⟩,leaf_adv330B1Span2p101_0_12_valid⟩,⟨leaf_adv330B1Span2p101_0_13_valid,leaf_adv330B1Span2p101_0_14_valid⟩⟩,leaf_adv330B1Span2p101_0_15_valid⟩

theorem middlePrimal_replay_adv330B1Span2p101_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p101_0.orders model_adv330B1Span2p101_0.signs := by
    simpa only [model_adv330B1Span2p101_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p101_0.orders model_adv330B1Span2p101_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p101_0.orders model_adv330B1Span2p101_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p101_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p101_0_0_valid
    · exact cap_adv330B1Span2p101_0_1_valid
    · exact cap_adv330B1Span2p101_0_2_valid
    · exact cap_adv330B1Span2p101_0_3_valid
    · exact cap_adv330B1Span2p101_0_4_valid
    · exact cap_adv330B1Span2p101_0_5_valid
    · exact cap_adv330B1Span2p101_0_6_valid
    · exact cap_adv330B1Span2p101_0_7_valid
    · exact cap_adv330B1Span2p101_0_8_valid
    · exact cap_adv330B1Span2p101_0_9_valid
    · exact cap_adv330B1Span2p101_0_10_valid
    · exact cap_adv330B1Span2p101_0_11_valid
    · exact cap_adv330B1Span2p101_0_12_valid
    · exact cap_adv330B1Span2p101_0_13_valid
    · exact cap_adv330B1Span2p101_0_14_valid
    · exact cap_adv330B1Span2p101_0_15_valid
    · exact cap_adv330B1Span2p101_0_16_valid
    · exact cap_adv330B1Span2p101_0_17_valid
    · exact cap_adv330B1Span2p101_0_18_valid
  have hExtra : model_adv330B1Span2p101_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p101_0.extra.bound := by
    simp only [model_adv330B1Span2p101_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p101_0.signs i (model_adv330B1Span2p101_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p101_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p101_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p101_0 valid_adv330B1Span2p101_0
private def cap_adv330B1Span2p101_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_1_2_valid : cap_adv330B1Span2p101_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p101_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p101_1_4_valid : cap_adv330B1Span2p101_1_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p101_1_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p101_1 : ChartReplay 128 77 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 13774197734257040744253341062077293725689766617585979875432879586042983812736849995109389293192220086155934961275573872815260106291832978630575093153881123343316508320903411328066606702106206650743601031694010649277285870937243097369637031618292970849013166613540752326176875227217560013386935447788168259954222462468878586978659472198571314380301855119926627722076709178154232960782265304232250629968813536979794032354026789482617378232394179634880255038696916117069439411343927740516546668897767356652112367110951699695245469376628754055998764559101728929402732678488440823299848702217181014146579302594816374347317127335016127633134108053428285794484025765119867979615012894261128149572658949212910856885781142655427384468879608394528730678999458092667061834252915156887666582237645253220596766338842250438215472293989910597229491096654408082669268379726251969242586825366891631532126801888711606424414195704156763989398570397467112382328969640584420176478240864274182666836696578762755703623757101205655995901578505751746549105296952976174646225003674750509421938852425714562418003279217886888350800056576262112117713321337299111404244124738467589709048172401824633890213572750370279723812933870849492807874501466904735704833746705142247482536526275245155988337413189963534882467031119387980864476285918369227240315000803446640030547146565256527096665287207064609618451941842121646043194180503021919893518249728296856223240401483349178835420672812057982849544900175964327487020090581603973846473074034289645941417780743667631044146795484945184582698537909025702637508152846858953090220206241210401470154340079947828372662074253305696203983906152695368420574245817007251875784239141026965314543668088792807150859439301185589781765286283903384857623506316463702979256487355025621521091264524928145846965184174358944449350008010420511971973603526059901413852745451873874140534554919028856806581388609677182633106875379516259997460510280445399552145399271395327637762725390648307887825123458522 j.val
  caps := ![cap_adv330B1Span2p101_0_0,cap_adv330B1Span2p101_0_14,cap_adv330B1Span2p101_1_2,cap_adv330B1Span2p101_0_16,cap_adv330B1Span2p101_1_4,cap_adv330B1Span2p101_0_15,cap_adv330B1Span2p101_0_17,cap_adv330B1Span2p101_0_18]
  extra := asRow 0 0

private def leaf_adv330B1Span2p101_1_0 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3734120850170972683014902106304646804078426819918031860922220714605108824517029025705309605423120844474414133134395686177355507173818677303452241052286876501543641908112518622767455130201059913279465930488163784611586094278256678972146842290299010 (-268802361804238383/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_1 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3540367078495145460217373904081562522391118782787961316328551040167626358645145724510159510703385655628489799102125546554037200945177205862046632366360429500784658504274258838635152812665692594705700682868691901508143291184747894117845826965864704 (-10194196648021671/2500000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_2 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3644457779189508349575623395893565632829799372070138269983827489250035692025408453586480845978581994053075553345871964964470764108908245109070903811983857031563771191694527191172018395664786363150106714526556464312767147837590611652216297782550658 (-209878342065640341/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_3 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3692679869784703192392517563638719199803022859452044020381047862621515123185957286728383101897945560732727210389786901219804001140999448654144959124913279333856693692178876853101212583460945694403531013638362056709053421723059685903979707450011777 (-531638433540578967/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_4 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3659252436212460269074480623194180943040163029296976544871072483521450217610059071394515332246338030448931932667431571435713189975763073450671266929411293109047827147275721020004209624711427430922450710105596834192744863177608084504906219343315202 (-1053651724972928793/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_5 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 2700890394843195438425748977415349666066386597955102924472093882952629063987270407786698420388144552259010061736193812187802401911260381010417394839721846434910526364489339468741041098365494794661923580176727819553890684284710212298705904227111041 (-2132168244057614388057/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_6 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 2481404260579189112105021948230677022195185468052620655985488753013873027368464210501046314820759868340821053136411335814959038401638287755828246799301181733872320913120418464809074694819431353947889343497889500645531123299302338280315864785150081 (-534889238236245285933/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_7 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3658426435924587124253138481818560524654100419371105715984082575824824610073964839274260279728454529224426973796015816609344490242614238505875028295544112648982673419544404843279255047420358135772068302888389355136498172875627799774546889133261059 (-1053413895721419609/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_8 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3551288973573025738505625713449796323697605338729587451997115770826971112662847074438750883620919322881611629776041095267213414821313892974749892306482958327464407815154119817534913260615510281830592135869304044286023702961464633608513971672756355 (-204512907982563951/50000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_9 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3691765283883212507815793964217131931295909458953725594342488671041964727524394488180429761707082582206330322650310764599487672873143358277937057009652155841399792613521173206973323076509963856843150419081629728379065352423187939546036021878632579 (-2149724431358394108861/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_10 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 2493702267135654588497027037875874899806042885926243531105301698215225110715055390029325791886263131660537857852889630611340105760396856342097281084813072966562584777898439759096643888153883482478827768800223621908545463648561715812099224119472388 (-2150794669564934047413/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_11 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3115406548326710768668981677318869701833495747791661303929488999697600783216987950202452439110378279716171181390307595366506992068100453686501288840654385614348840842200704445622130548871802776639570554917218389414442294842903416377047832703541508 (-1054832125067445962877/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_12 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 1921578528198904161747443898915174495998937231564306186939788994917912676921945403184407892676906153652685587163057830678941992935169600360588678452994108790345386900628829793315096889003650911905997963534425860537998590575391203755475621808804100 (-2144006413380535566357/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_13 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 1934466002859395832894501382713555706219155001744714303216455875064300471199550249650277964546310815256529263804377528251611750435715002311932713025458725348252189649158855403144023801107654654935353801093119429489542611093843097546682336630276356 (-427480586032325415903/100000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_14 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 2845615428505969906697596632187592275319590973792512992290786002709112864225967321020232129042551223387918431702878866800214805413315692174832972047146873035746854941700244907086702366425353333129732752932139622307137684596989319471265283344273668 (-1049796172116429934917/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_15 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 1553860740041438958836678091827000400967901140538694359314620923350789585502460028106386609191901020749646459917859333604570084588940896896941530598145602893411016498092207916281283518606581940538876941114215869000239400439946207260074831906418948 (-1072165465504592855313/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_16 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3638228212752521464727171649916488491867679389538170874424205255368018521241240479613640527928819731633126602439951209998112008410737557289571678291622601155718838118591393653878708749714394739701220959784813586781786553484371155266680886661517441 (-1047597959582871171/250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_17 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 3078846372176789182638427790846448854682622718999679557338199991170490375966346305129180102920425018805460409786358755503356049338821790495661456326546641032812936736766452307297789413845649719194396029158962977396807203413402587767058703853420675 (-1019858005532765808669/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_18 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 2714892990729861358293349869993001081053582250680656300650068278440870877957107968865030579028177036838734595041419571871196560607646821802662597809967426209617099000539031738819347919210651712130830151332911737734131344282257996953942617139523722 (-526266870622734483591/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p101_1_19 : ReplayLeaf 77 8 := (decodeReplayLeaf 16 1655278270215363679651588793450773811887356685670349700617315004667713970177407568090940047675274527413366473014107020638731977472855759877840287713742458506688502345081070107348561045371620688470907841568582179029143827808450650387307743953080580 (-2124587048895396384381/500000000000000000000:ℚ) true)

private def tree_adv330B1Span2p101_1 : ChartTree 77 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv330B1Span2p101_1_0)
              (.leaf leaf_adv330B1Span2p101_1_1))
            (.leaf leaf_adv330B1Span2p101_1_2))
          (.leaf leaf_adv330B1Span2p101_1_3))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv330B1Span2p101_1_4)
            (.leaf leaf_adv330B1Span2p101_1_5))
          (.leaf leaf_adv330B1Span2p101_1_6)))
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_adv330B1Span2p101_1_7)
            (.leaf leaf_adv330B1Span2p101_1_8))
          (.leaf leaf_adv330B1Span2p101_1_9))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv330B1Span2p101_1_10)
            (.split 1 true
              (.leaf leaf_adv330B1Span2p101_1_11)
              (.leaf leaf_adv330B1Span2p101_1_12)))
          (.split 1 false
            (.leaf leaf_adv330B1Span2p101_1_13)
            (.split 1 true
              (.leaf leaf_adv330B1Span2p101_1_14)
              (.leaf leaf_adv330B1Span2p101_1_15))))))
    (.split 0 false
      (.leaf leaf_adv330B1Span2p101_1_16)
      (.split 0 true
        (.leaf leaf_adv330B1Span2p101_1_17)
        (.split 2 false
          (.leaf leaf_adv330B1Span2p101_1_18)
          (.leaf leaf_adv330B1Span2p101_1_19))))

private theorem support_adv330B1Span2p101_1 : ∀ j, ((model_adv330B1Span2p101_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p101_1_0_valid : leaf_adv330B1Span2p101_1_0.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv330B1Span2p101_1_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_1_valid : leaf_adv330B1Span2p101_1_1.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B1Span2p101_1_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_2_valid : leaf_adv330B1Span2p101_1_2.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B1Span2p101_1_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_3_valid : leaf_adv330B1Span2p101_1_3.Valid model_adv330B1Span2p101_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span2p101_1_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_4_valid : leaf_adv330B1Span2p101_1_4.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B1Span2p101_1_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_5_valid : leaf_adv330B1Span2p101_1_5.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span2p101_1_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_6_valid : leaf_adv330B1Span2p101_1_6.Valid model_adv330B1Span2p101_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span2p101_1_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_7_valid : leaf_adv330B1Span2p101_1_7.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_adv330B1Span2p101_1_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_8_valid : leaf_adv330B1Span2p101_1_8.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span2p101_1_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_9_valid : leaf_adv330B1Span2p101_1_9.Valid model_adv330B1Span2p101_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv330B1Span2p101_1_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_10_valid : leaf_adv330B1Span2p101_1_10.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_adv330B1Span2p101_1_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_11_valid : leaf_adv330B1Span2p101_1_11.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B1Span2p101_1_11 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_12_valid : leaf_adv330B1Span2p101_1_12.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_adv330B1Span2p101_1_12 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_13_valid : leaf_adv330B1Span2p101_1_13.Valid model_adv330B1Span2p101_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_adv330B1Span2p101_1_13 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_14_valid : leaf_adv330B1Span2p101_1_14.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B1Span2p101_1_14 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_15_valid : leaf_adv330B1Span2p101_1_15.Valid model_adv330B1Span2p101_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv330B1Span2p101_1_15 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_16_valid : leaf_adv330B1Span2p101_1_16.Valid model_adv330B1Span2p101_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv330B1Span2p101_1_16 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_17_valid : leaf_adv330B1Span2p101_1_17.Valid model_adv330B1Span2p101_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv330B1Span2p101_1_17 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_18_valid : leaf_adv330B1Span2p101_1_18.Valid model_adv330B1Span2p101_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv330B1Span2p101_1_18 (by decide +kernel)
private theorem leaf_adv330B1Span2p101_1_19_valid : leaf_adv330B1Span2p101_1_19.Valid model_adv330B1Span2p101_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p101_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv330B1Span2p101_1_19 (by decide +kernel)

private theorem valid_adv330B1Span2p101_1 : tree_adv330B1Span2p101_1.Valid model_adv330B1Span2p101_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B1Span2p101_1_0_valid,leaf_adv330B1Span2p101_1_1_valid⟩,leaf_adv330B1Span2p101_1_2_valid⟩,leaf_adv330B1Span2p101_1_3_valid⟩,⟨⟨leaf_adv330B1Span2p101_1_4_valid,leaf_adv330B1Span2p101_1_5_valid⟩,leaf_adv330B1Span2p101_1_6_valid⟩⟩,⟨⟨⟨leaf_adv330B1Span2p101_1_7_valid,leaf_adv330B1Span2p101_1_8_valid⟩,leaf_adv330B1Span2p101_1_9_valid⟩,⟨⟨leaf_adv330B1Span2p101_1_10_valid,⟨leaf_adv330B1Span2p101_1_11_valid,leaf_adv330B1Span2p101_1_12_valid⟩⟩,⟨leaf_adv330B1Span2p101_1_13_valid,⟨leaf_adv330B1Span2p101_1_14_valid,leaf_adv330B1Span2p101_1_15_valid⟩⟩⟩⟩⟩,⟨leaf_adv330B1Span2p101_1_16_valid,⟨leaf_adv330B1Span2p101_1_17_valid,⟨leaf_adv330B1Span2p101_1_18_valid,leaf_adv330B1Span2p101_1_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p101_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p101_1.orders model_adv330B1Span2p101_1.signs := by
    simpa only [model_adv330B1Span2p101_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p101_1.orders model_adv330B1Span2p101_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p101_1.orders model_adv330B1Span2p101_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p101_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p101_0_0_valid
    · exact cap_adv330B1Span2p101_0_14_valid
    · exact cap_adv330B1Span2p101_1_2_valid
    · exact cap_adv330B1Span2p101_0_16_valid
    · exact cap_adv330B1Span2p101_1_4_valid
    · exact cap_adv330B1Span2p101_0_15_valid
    · exact cap_adv330B1Span2p101_0_17_valid
    · exact cap_adv330B1Span2p101_0_18_valid
  have hExtra : model_adv330B1Span2p101_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p101_1.extra.bound := by
    simp only [model_adv330B1Span2p101_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p101_1.signs i (model_adv330B1Span2p101_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p101_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p101_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p101_1 valid_adv330B1Span2p101_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p101_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p101_1 p ha hb X h

#print axioms solution
