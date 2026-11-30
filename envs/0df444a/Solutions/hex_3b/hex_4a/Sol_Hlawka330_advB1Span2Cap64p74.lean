-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p74
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:11:02.693122+00:00
-- url     : https://prove2.me/submissions/9d8aedd6-eb3f-43ea-80b3-6d6dba654b57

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
private def cap_Hlawka330_advB1Span2Cap64p74_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_0_valid : cap_Hlawka330_advB1Span2Cap64p74_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_1_valid : cap_Hlawka330_advB1Span2Cap64p74_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_2_valid : cap_Hlawka330_advB1Span2Cap64p74_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_3_valid : cap_Hlawka330_advB1Span2Cap64p74_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(5091907/50000000:ℚ),(1125603/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_4_valid : cap_Hlawka330_advB1Span2Cap64p74_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_5_valid : cap_Hlawka330_advB1Span2Cap64p74_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_6_valid : cap_Hlawka330_advB1Span2Cap64p74_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_7_valid : cap_Hlawka330_advB1Span2Cap64p74_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_8_valid : cap_Hlawka330_advB1Span2Cap64p74_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_9_valid : cap_Hlawka330_advB1Span2Cap64p74_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_10_valid : cap_Hlawka330_advB1Span2Cap64p74_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_0_11_valid : cap_Hlawka330_advB1Span2Cap64p74_0_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_0_11) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p74_0 : ChartReplay 128 38 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 314820185299100312495370005620753549592617826952360627633976997343793663940056188489703913536264548872156742552776652432178948707679795743799798553089068174443649841768207303668669639409175246876460309781939375760112886509566536904037400424294229699082448966516714615395307387370056888675215005113355422993033748692003264265862738217742042528231171934265036250243518690475493077872802418464810912268190716107647948121039623061977492229351575350818741964407777477351896356720492228483451193199482063885065261248742931900844237946391809741004821617885283199412716723878762216707336736393164234840692155396806829115989193641491697356604290765549194906970253209604884666400931255898504158521633140636521059918191909876927233317517813489182942619232504289023146085979511802913741296416885627049685708234486639141377318056050873907731078512367924611123480847658855368478239298585411001659636030108378962591296076571201693812250996441037619110154085020157921094003586288750781957576190394013 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p74_0_0,cap_Hlawka330_advB1Span2Cap64p74_0_1,cap_Hlawka330_advB1Span2Cap64p74_0_2,cap_Hlawka330_advB1Span2Cap64p74_0_3,cap_Hlawka330_advB1Span2Cap64p74_0_4,cap_Hlawka330_advB1Span2Cap64p74_0_5,cap_Hlawka330_advB1Span2Cap64p74_0_6,cap_Hlawka330_advB1Span2Cap64p74_0_7,cap_Hlawka330_advB1Span2Cap64p74_0_8,cap_Hlawka330_advB1Span2Cap64p74_0_9,cap_Hlawka330_advB1Span2Cap64p74_0_10,cap_Hlawka330_advB1Span2Cap64p74_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_0_0 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3735578019700007839297675511698596071820033809339749469676782631360638193211459739003142129355514332267173692531418897908042381917331096188679758002155080271704300555105190493169196380080109534366553833945739142441743619875071289450501590917579008 (-26890726443974481/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_1 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3711359791279788035585853100245689275153862326835409502203285244619060158732982658214755962240538913266883386022504602474640587430541822463006527834395747391964464450296289642555338794178252871524910080909200004725719560454207215005468355520364800 (-106865559180010047/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_2 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3621921661597708936732458748904471302888751690851055320290563408312144424702551209696418886368687864993543818176808473107615413375602370453374220230394171664428751099398097919099163405588235684399879525585140286020174840592567556213265208561389696 (-1042902636489380487/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_3 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3683683337827385191793221742995653028416066968623879874939409172395887822561203555871211023609188680169369936126655177649371864672424059491115598001619300691075211942942664645243004327637155072398754244144227878153829335943301899099239675895218433 (-265171595635276911/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_4 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3342255108214146719464054665778663877972917233813429970917506318547687111453551500536033084638821252796747976968123740378676242053393541914640633381891802438269539074132273178721252231986094714796591471344162298528264982704223463973048883937681538 (-481187473735572117/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_5 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3140686710139229077923174406735495437107535199654265954402026798955950102625115377219223577879308423508840557212124131338996768600883332139654945984109447882297201427576419620059730254385276141826354236239060465624771815120925794003415831557345410 (-452167493000368539/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_6 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3464380652101077332470313378863333140030680133874928916749339026682536214624840627984743285079200257159440785056528265121221974333673529796929497216731924755627942379669067914288356514323347651106135611029358283692548681322325333992187338221035650 (-997540013303887539/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_7 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3556706370642702503721217750021873092478941577289058492365368782314953039123584744266894625476091158099565270743880185840588238620434950104337562998132933009529452267729600415606884302897056042349608263123803794485536245236179461205657368210501760 (-1024124417734480353/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_8 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3699383776889022214280742829357680833821717464370606235223736951297343737133498972997460027008732995009327255998004670627841495846785391252458436131536720631321004193183712957415259361692422205481730408741658053795217328475394990578674009012953220 (-21304144294739703/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_0_9 : ReplayLeaf 38 12 := (decodeReplayLeaf 16 3712325429166781752880049889671590943362620754888321314382501035154926291780131351507796712406393052491469758504962174639394753824476511350673134019390624179383640139784498264080839605197646043985541461741557885008132842011082365786320332685308038 (-1068933663286032297/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_0 : ChartTree 38 12 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_0_9)

private theorem support_Hlawka330_advB1Span2Cap64p74_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_0.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p74_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_1.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p74_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_2.Valid model_Hlawka330_advB1Span2Cap64p74_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p74_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_3.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p74_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_4.Valid model_Hlawka330_advB1Span2Cap64p74_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p74_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_5.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p74_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_6.Valid model_Hlawka330_advB1Span2Cap64p74_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p74_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_7.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p74_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_8.Valid model_Hlawka330_advB1Span2Cap64p74_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p74_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p74_0_9.Valid model_Hlawka330_advB1Span2Cap64p74_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p74_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_0 : tree_Hlawka330_advB1Span2Cap64p74_0.Valid model_Hlawka330_advB1Span2Cap64p74_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p74_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p74_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_0_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_0.orders model_Hlawka330_advB1Span2Cap64p74_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_0.orders model_Hlawka330_advB1Span2Cap64p74_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_0.orders model_Hlawka330_advB1Span2Cap64p74_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_10_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p74_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_0.signs i (model_Hlawka330_advB1Span2Cap64p74_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_0 valid_Hlawka330_advB1Span2Cap64p74_0

private def model_Hlawka330_advB1Span2Cap64p74_1 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 43827895343863751459433982624110601710657614787311937591771348338123184162095691278026266278085347761199013290500567096307930072715977778775712748952622367 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3735767146468747358036439723220366493162493501740523733574008106371742689290857588787363727862614661490976802496759177767894210820869432340405953561398688834390603098875353993216861454716333274900641252476487534528660312885975078663110638236553271 (-1075683500132186583/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_1 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p74_1_0

private theorem support_Hlawka330_advB1Span2Cap64p74_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_1_0.Valid model_Hlawka330_advB1Span2Cap64p74_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p74_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_1 : tree_Hlawka330_advB1Span2Cap64p74_1.Valid model_Hlawka330_advB1Span2Cap64p74_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p74_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_1.orders model_Hlawka330_advB1Span2Cap64p74_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_1.orders model_Hlawka330_advB1Span2Cap64p74_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_1.orders model_Hlawka330_advB1Span2Cap64p74_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p74_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_1.signs i (model_Hlawka330_advB1Span2Cap64p74_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_1 valid_Hlawka330_advB1Span2Cap64p74_1
private def cap_Hlawka330_advB1Span2Cap64p74_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_2_0_valid : cap_Hlawka330_advB1Span2Cap64p74_2_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_2_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p74_2 : ChartReplay 128 12 2 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 8234594609117364465193275417110865165028132749051690306735664364006314583960163107000816891341662242242917278104273683150040308183853544100612331066480564357274433676637165164798051204484264295349513157422300130599057501015540572714684102026671350012105762061081462423591875536651311292029254483085402018601141 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p74_2_0,cap_Hlawka330_advB1Span2Cap64p74_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_2_0 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 3737236948759501114736429801461439665046438774813011102449203998652010676877872445284261033815586139058650824274536436351441277220010159322003312327188668983063095727439100124167934196573118183967061342052174801630782064343098346829948813413187840 (-1076106712283944287/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_2_1 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 3588028170282311400464449237194668373458363208104811673019857830873322742782617948724988189491599957526561668648240555347460057108147969888255377492281604464614591416753930354359078833036985832622949589922902016236344812440979955852670123582685441 (-516571635961151487/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_2 : ChartTree 12 2 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_2_0)
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_2_1)

private theorem support_Hlawka330_advB1Span2Cap64p74_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_2_0.Valid model_Hlawka330_advB1Span2Cap64p74_2 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p74_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p74_2_1.Valid model_Hlawka330_advB1Span2Cap64p74_2 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p74_2_1 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_2 : tree_Hlawka330_advB1Span2Cap64p74_2.Valid model_Hlawka330_advB1Span2Cap64p74_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p74_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p74_2_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_2.orders model_Hlawka330_advB1Span2Cap64p74_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_2.orders model_Hlawka330_advB1Span2Cap64p74_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_2.orders model_Hlawka330_advB1Span2Cap64p74_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p74_2_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p74_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_2.signs i (model_Hlawka330_advB1Span2Cap64p74_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_2 valid_Hlawka330_advB1Span2Cap64p74_2
private def model_Hlawka330_advB1Span2Cap64p74_3 : ChartReplay 128 22 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 222776441825507480617727852184332960608360662051645974273104361485454263052701957956059408717659942070365253516479012576279544707110920908965307952100449020528037499954000938347151377124793794163162013591643224302540295099127539083272392564660700417398066528939502453796611284255441407187051558718033754911598652596017028805338001919844102067472871322716888310218228256747058271825980685366506708172425172323848058045461852693331895495422725330742429542016223034244348570397424667057992601350845043253822853563843026226219215379597837321354092211606399461181585287223168 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p74_0_10,cap_Hlawka330_advB1Span2Cap64p74_0_1,cap_Hlawka330_advB1Span2Cap64p74_0_9,cap_Hlawka330_advB1Span2Cap64p74_2_0,cap_Hlawka330_advB1Span2Cap64p74_0_7,cap_Hlawka330_advB1Span2Cap64p74_0_8,cap_Hlawka330_advB1Span2Cap64p74_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_3_0 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3735395795368084506404863321184253028740770778265885611883402975823637694091519093305200657567699831797554919071808615256999019015016597792936845147162928817329695280355039854257171179176383979932428252355778196386930288876000723336531535169876096 (-21511531597320429/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_3_1 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3426280789743512873292306956626153300880465405491060435197546326060374541048174924130901254112230647571140392589141919726778046739256208757552691539324434606076988842238930522597010597143278186813590258127687558992797401114361644925924771506847874 (-986569445519016537/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_3_2 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3602438114128804304913839022219263407376391463687236425591457662601142478984918009123463620470190157878983768031116355820538705467637670260550458744253874289029747250305646400633088744378585895793316264655832986376157152011162517583601781562945666 (-1037292493474369971/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_3_3 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3407382985667446789118037658094306730692442821890220859741846500410039554631385040568457256814502679230868895343089619448014685405819419895020714545682242709994157608147682405110798169203427068345881106959834704409692464154029834567806264637948032 (-981127986897977997/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_3_4 : ReplayLeaf 22 7 := (decodeReplayLeaf 16 3570379733316744048020564557788492519356478209679383049096050048914001723564049549583522203363736956221195089266944390951294626776125518496581895768947503127058363713797638264085921284965381249983600882333482165463161790830536210544274144338514050 (-1028061557394325359/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_3 : ChartTree 22 7 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p74_3_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p74_3_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p74_3_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p74_3_3))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_3_4)

private theorem support_Hlawka330_advB1Span2Cap64p74_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_3_0.Valid model_Hlawka330_advB1Span2Cap64p74_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p74_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p74_3_1.Valid model_Hlawka330_advB1Span2Cap64p74_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p74_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p74_3_2.Valid model_Hlawka330_advB1Span2Cap64p74_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p74_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p74_3_3.Valid model_Hlawka330_advB1Span2Cap64p74_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p74_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p74_3_4.Valid model_Hlawka330_advB1Span2Cap64p74_3 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p74_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_3 : tree_Hlawka330_advB1Span2Cap64p74_3.Valid model_Hlawka330_advB1Span2Cap64p74_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p74_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p74_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_3_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_3_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_3_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_3.orders model_Hlawka330_advB1Span2Cap64p74_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_3.orders model_Hlawka330_advB1Span2Cap64p74_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_3.orders model_Hlawka330_advB1Span2Cap64p74_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_10_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_2_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p74_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_3.signs i (model_Hlawka330_advB1Span2Cap64p74_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_3 valid_Hlawka330_advB1Span2Cap64p74_3
private def cap_Hlawka330_advB1Span2Cap64p74_4_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(568489/50000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_4_3_valid : cap_Hlawka330_advB1Span2Cap64p74_4_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_4_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p74_4_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p74_4_11_valid : cap_Hlawka330_advB1Span2Cap64p74_4_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p74_4_11) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p74_4 : ChartReplay 128 41 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 164573819740215475594280156292817490000660308341933713160218013384295049821479859235362820083173864079651329500556271445087501027304927768498500692951168792792775350900949658100518466545046355039746746346709106176685574796685923502386159182325196100460272965852792551105526119356811132752114675822559125009401159341837665539591585620946142915636493329291925492544237262217022968423778472283599574683821735822880923703990441806001528469831739475871436732040961043547745372923406856035468814688024958120326478834507026316168432198386783104848574678768679093660325671666325980518283813785535936382022112185571823090713835161236084120997623121931518275150602709069731866473387920404066251696665016931080762086015294253354774404404472375085713663253828617208729290053035766799670923240122747046797008461058305803119390627996368642116706513958772750928535431663028956269507689369492768824626766412778348986710596672981522431474359481315918987524635746681574798725970367034762976061681743658577072031057265622330614485585659961228905496571933370845271296135366040923945 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p74_0_1,cap_Hlawka330_advB1Span2Cap64p74_0_0,cap_Hlawka330_advB1Span2Cap64p74_0_2,cap_Hlawka330_advB1Span2Cap64p74_4_3,cap_Hlawka330_advB1Span2Cap64p74_0_4,cap_Hlawka330_advB1Span2Cap64p74_0_7,cap_Hlawka330_advB1Span2Cap64p74_0_8,cap_Hlawka330_advB1Span2Cap64p74_0_10,cap_Hlawka330_advB1Span2Cap64p74_0_9,cap_Hlawka330_advB1Span2Cap64p74_2_0,cap_Hlawka330_advB1Span2Cap64p74_0_11,cap_Hlawka330_advB1Span2Cap64p74_4_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_4_0 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3734336440621991707170478950706822949661478760320430108490830770787291321740775670127487986903850408357462320000482598635478691657090177214399617789437764042937955735565722454449823983563673488217650719116407077575002333471493656745610273014153346 (-537635763383786913/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_1 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3667659187502576961747146478467471666041284688781313038037003176805252782004405667926284672118248200003842687992783530534468214513552389671776531403933466706995946844929741701603062493134908791187890538782345357280437174188886780879734963520405632 (-1056072374266990113/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_2 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3640520863652451879893826686748519818565437722305053861034130817606055500177421308119879096352223702160245621668785184160063749931576864979569137049355091940830965435720297861748895765395970640420086874575691634466660912359232747615391205538689152 (-1048258129380448749/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_3 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3699568866383397197030419116725166808149524972148935030733084059110669795434882957370727206793497299425463985009340859284860566133672912404125090149744947974568020368055743915356732489608418239266609284470567029276897184897478998142590047855255680 (-1065260502693610659/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_4 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3381777054884178858919118859708211181263494201710084625917011717012414329556433241666025086490591159028265930194448169759618273419528036227653330928715420081707051950007392484524345225602782740263110003672049664854923214398399393880985490693431424 (-97375495911656283/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_5 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3167351631011550857936054878631561920641562549000213170741849315828311251676526988190835855184413023937266300515191250969851073901523532043607169162486824902978944468326902145036792191629836842037951027597674600617325670553591244750360157464858754 (-912012919813749201561/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_6 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3525583777934274496745318150850603137554594300166692403135110183294305043578023644167743767259990369820468921141092668791891492613589990268577525618021723426391847581760873523614967894959675804555568791744862754895010845384577540447529141785256064 (-101516292438327543/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_7 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3622186063998130544264435623284325847261324577164952820557427706501192545318349677868394989948276908616683223785189419175506377687790825669086082305214244818954079124897239115630345391662473389033088634972755600248733217667874979353290955572404352 (-1042978764103309443/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_8 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3649183213480184067529355191321383720779238534988335895194422012557400198015396403194608207651870457904785048758742427865621801532184993262932243145866891895048279979432612097905541785508440827991378555982492461424218000044089038479552970755965056 (-65672023219787391/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_4_9 : ReplayLeaf 41 12 := (decodeReplayLeaf 16 3715076323730452535751162309720942379871726365138341827248856144569511838574527358594210198080099206620362689936729601066276592727788003113495079710155578098394392769375969511506439066553473992827665810881207810307611404759441878320305637964177538 (-267431437608521097/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_4 : ChartTree 41 12 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_0)
                    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_1))
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_2))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_3))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_4))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_6))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_8))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_4_9)

private theorem support_Hlawka330_advB1Span2Cap64p74_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_0.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p74_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_1_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_1.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p74_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_2_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_2.Valid model_Hlawka330_advB1Span2Cap64p74_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p74_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_3_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_3.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p74_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_4_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_4.Valid model_Hlawka330_advB1Span2Cap64p74_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p74_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_5_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_5.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p74_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_6_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_6.Valid model_Hlawka330_advB1Span2Cap64p74_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p74_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_7_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_7.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p74_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_8_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_8.Valid model_Hlawka330_advB1Span2Cap64p74_4 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p74_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_4_9_valid : leaf_Hlawka330_advB1Span2Cap64p74_4_9.Valid model_Hlawka330_advB1Span2Cap64p74_4 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p74_4_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_4 : tree_Hlawka330_advB1Span2Cap64p74_4.Valid model_Hlawka330_advB1Span2Cap64p74_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p74_4_0_valid,leaf_Hlawka330_advB1Span2Cap64p74_4_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_6_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_8_valid⟩,leaf_Hlawka330_advB1Span2Cap64p74_4_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_4.orders model_Hlawka330_advB1Span2Cap64p74_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_4.orders model_Hlawka330_advB1Span2Cap64p74_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_4.orders model_Hlawka330_advB1Span2Cap64p74_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_4_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_10_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_2_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_11_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_4_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p74_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_4.signs i (model_Hlawka330_advB1Span2Cap64p74_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_4 valid_Hlawka330_advB1Span2Cap64p74_4

private def model_Hlawka330_advB1Span2Cap64p74_5 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1476795751691701149057027977013228285319550139274273033528168503561534944903043516268539702631698612399628037540339371275398349756 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_5_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3736935038777893348104984288922531139097249712249484935617570464412420369184168810008612479752297397379534648496397007986390602341181275285071429141409061799912975551901954828441174199646962148129409027354443620635720246991287030313344465265492002 (-1076019793782258987/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_5 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p74_5_0

private theorem support_Hlawka330_advB1Span2Cap64p74_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_5_0.Valid model_Hlawka330_advB1Span2Cap64p74_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p74_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_5 : tree_Hlawka330_advB1Span2Cap64p74_5.Valid model_Hlawka330_advB1Span2Cap64p74_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p74_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_5.orders model_Hlawka330_advB1Span2Cap64p74_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_5.orders model_Hlawka330_advB1Span2Cap64p74_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_5.orders model_Hlawka330_advB1Span2Cap64p74_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p74_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_5.signs i (model_Hlawka330_advB1Span2Cap64p74_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_5 valid_Hlawka330_advB1Span2Cap64p74_5
private def model_Hlawka330_advB1Span2Cap64p74_6 : ChartReplay 128 14 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 134634491179280567574403797970320652480698277877849335723759726969459288195920976389948322330810451980326376791180373774828235014997819322769182434385673919606103747077500010134019129548920690969387356236592887086676495997440542767463858059637959662474520374381174201918034652021602958842547872708580326748364883626978107633676728680024008121979064210166543676408 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p74_2_0,cap_Hlawka330_advB1Span2Cap64p74_0_11,cap_Hlawka330_advB1Span2Cap64p74_0_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p74_6_0 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 3722992741537368665370966186589062192074294983684782572983715832862139811342723601930450961360000949133789295901834293891695339618393762052185172453575294409351158322747471345309866846207349413378382078052868603857304624732097728263669453458317440 (-26800130065444441161/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_6_1 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 3592595812262696949903388170576091659939228523859387989692389313430829250236612857543846026630975562870259482755998350076706954449427676581839565979904137653292927680157204068031199391700558074769166429336033153371415376142596717121456184027676800 (-103445849173644772629/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p74_6_2 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 2791321433549421224200839940952181805373775866914198234926298468656532116233313570355877488558876185560835469222663543585881401305155665240892557983979405506996432180558583889852668564965136341003935761293820797555254460188887318487726289064169600 (-21362488125304167/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p74_6 : ChartTree 14 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p74_6_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p74_6_1)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p74_6_2))

private theorem support_Hlawka330_advB1Span2Cap64p74_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p74_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p74_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p74_6_0.Valid model_Hlawka330_advB1Span2Cap64p74_6 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_6) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p74_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p74_6_1.Valid model_Hlawka330_advB1Span2Cap64p74_6 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p74_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p74_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p74_6_2.Valid model_Hlawka330_advB1Span2Cap64p74_6 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p74_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p74_6_2 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p74_6 : tree_Hlawka330_advB1Span2Cap64p74_6.Valid model_Hlawka330_advB1Span2Cap64p74_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p74_6_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p74_6_1_valid,leaf_Hlawka330_advB1Span2Cap64p74_6_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p74_6.orders model_Hlawka330_advB1Span2Cap64p74_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p74_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p74_6.orders model_Hlawka330_advB1Span2Cap64p74_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p74_6.orders model_Hlawka330_advB1Span2Cap64p74_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p74_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p74_2_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_11_valid
    · exact cap_Hlawka330_advB1Span2Cap64p74_0_10_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p74_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p74_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p74_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p74_6.signs i (model_Hlawka330_advB1Span2Cap64p74_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p74_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p74_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p74_6 valid_Hlawka330_advB1Span2Cap64p74_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p74_6 p ha hb X h

#print axioms solution
