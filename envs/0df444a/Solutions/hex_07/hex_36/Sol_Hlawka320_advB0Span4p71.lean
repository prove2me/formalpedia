-- Prove2me | solution 1 for Hlawka320.advB0Span4p71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:44:23.701068+00:00
-- url     : https://prove2.me/submissions/f9e88d4b-6177-4e62-8b98-d395127ca0cf

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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
private def cap_adv320B0Span4p71_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_0_valid : cap_adv320B0Span4p71_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_1_valid : cap_adv320B0Span4p71_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_2_valid : cap_adv320B0Span4p71_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_3_valid : cap_adv320B0Span4p71_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_4_valid : cap_adv320B0Span4p71_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_5_valid : cap_adv320B0Span4p71_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_6_valid : cap_adv320B0Span4p71_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_7_valid : cap_adv320B0Span4p71_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_8_valid : cap_adv320B0Span4p71_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_9_valid : cap_adv320B0Span4p71_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_10_valid : cap_adv320B0Span4p71_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_11_valid : cap_adv320B0Span4p71_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_0_12_valid : cap_adv320B0Span4p71_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p71_0 : ChartReplay 64 85 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 4123490426062277290292803840349413190958409907174830367172550711147967740756722027760660670438755793601965761937312709037991692634554092100323552066092265466438829826491443156867783200479689787680533782380508479019257814119865115434149818057374742284671468649333333225734546787889494593015971568375530107506534482400948326657835861496628196325075354640816613234747154444481501068537793994598584112782822267319203691890843122544209771995381684526447613057244903364566096474931862826323923114230758158754103622979987583678854191834566587281329496384885093638791415536043311108812563318441454271432250399962773860116141316659784429432383913905708322030648667402021383177889248702799277906561849137282804165014867005134929787778610718162679176621138840383012842789872109614616901572692569075444042913755636343102433578917347150892236306509989423057074740695403975957244049013534096033813306841849276853034915508377223712434764065813783040574844880480734737683535478871763577234453665082973349040262496246838312821092746684402325521868476287031413700927576487290277578590370870097337545517661121743905758285309545391495002091961298985270769581818358234399236093291663052983397452474481591542313438051122073221959283613087176084161359625796332600309566482130446775941996540276299816555563263982059348354328545702886369252916449471254852240055801960219330328619184427794237272539804621199206351672082716767824425921500922415028061601390387536164466016998848691529731722812789176372824213417835873004731316497791439341226692410692781413901402581466674376982512220985852194205499010641425924932087316029911810354817674277358354113932733608643672197569620709001781298727058774747342231776917934883359346093500807734951044012202322006462053004491165378794423971364086372944702471322222657186522547458500107093048765154410599000107322756324215302451533425945328084198253415025258966494310443766820438891020505235303153742638808152065165827682046522054004842841354126162491622293795658204038603347945959835180197858898139010317606149040743703709095974025327265429937372815856655577247488373220452591918392280369883560868911752892942764066756604945001407460908443260333757065585002658308248543223432389195825898373 j.val
  caps := ![cap_adv320B0Span4p71_0_0,cap_adv320B0Span4p71_0_1,cap_adv320B0Span4p71_0_2,cap_adv320B0Span4p71_0_3,cap_adv320B0Span4p71_0_4,cap_adv320B0Span4p71_0_5,cap_adv320B0Span4p71_0_6,cap_adv320B0Span4p71_0_7,cap_adv320B0Span4p71_0_8,cap_adv320B0Span4p71_0_9,cap_adv320B0Span4p71_0_10,cap_adv320B0Span4p71_0_11,cap_adv320B0Span4p71_0_12]
  extra := asRow 0 0

private def leaf_adv320B0Span4p71_0_0 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3449743579012964129540249186361637948146810381174038697159717103300301036876081176517967407712213946778246827633367010348252640328599436629701236840189321560746513091372046027516232309316513896967632768122033611445863219982370401978444967826555136 (-124165671244738821951/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_1 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3422559803267583317755025066545026328021329193138325659140941487036937106584809486904658242584409488666439510957325543674731543807006808156073671231336346749022507606177546902748047695668043029482911934244042503727207561004519077592737718674850048 (-492749008637907747/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_2 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3384534304899105905799994466219857344289659885859773905199457111641652955862952587235491411722351742261478842305061364513257025472444559056257535335666923467780170620676442019107137371605301939450499575810925149092558064643342047938809213847683328 (-19490978035787939073/5000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_3 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3370130768597731642040287822720747667415204590874269983079958519212540548965933364923111848943566593848822667753343116131225341183888245112264230389772782914627860783748886961652398803323549723868158081587088901827802198706634483070698711142465666 (-485200747849413933/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_4 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3124863407702279462572339168957887856380659693596564060974782450922642462646718409723582118949099570906377202838569830986985735057318575232461642218757027441305050504353764783286176546313766015810493474730365833133562086804459170429113285037269120 (-899778773816360547/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_5 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3260748112855211815303357641870953986201063036347794823872255095256946830107221735693113499984079287682150994502761828859016621132466488667581963142934990411135895563993715078427726786369770639162099812713410360321737369525810204752285483322245384 (-469452844696832511/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_6 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3443500337937003224731529463402671559989314128931657690394290865724789959726882573413567034135701741965985174977285446240808590141429537990346936568006359303142542843034601174316985650472416043970973175599338125141066989485825088390775014410617096 (-19830553641830583/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_7 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3429197551166201796827141242122153012960113525645532565116066120856618966701258352174514932323705897124013844979555040852614440972583830810355249243845917910175907572288694011392244775783959964119601458808755152077489750213721523837068186523492482 (-493704647430605307/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_8 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3231897776299445508323283744162837370859006108111726440209625069948039307750809857457818417627680675728097422380627970972559309860096043451595285046230153688298888557566793820806594050228402388552561506716381645254396481034781248244013868736991360 (-1861196893662490497729/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_9 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3402620434499556588805320759484861047539250233952539166545148535221455722545634387953939322712046103100908327314317542720180210200264743282523926480047686198243889100211982902758894554268016887317246055822201759483060945341767973904406265111183624 (-61234790114568237/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_10 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3414264454702972826656610527272914545289052879194856958870683578245154024657070076748581173413222346831117743632501340447529005083931357092366764334832600625152539034544184194577734686450485511970098338035312481890487137701168472191268407464362240 (-122888678687685034923/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_11 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3375965776118198110217223623294262036143475182149866478604106986254613471670265841255701663828857567072482261134016224634780469964665947718266752178747885909785581158938503618401817684550182903772054940587816049679273677918111183389116687393693952 (-486040830294438844917/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_12 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3045845326871211567771697249779939949659235336696880525754944628478329544812544233498766149459059946358174163528779570645426233569980849274824904794056794579583712393902677581130154134147038580661431117701390340695291277256046055665056116986466560 (-495743128339816838379/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_13 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3331764472179098286847022178654284368846595678535388574886479500043499311567190353722937218452697926320134853033109480029426915425885977951946331654654383084508298834410185069932512851064009220195137653422224814773051701561102091977806811847557248 (-1948869272306658530049/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_14 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 3377848969256858948275606683639439570934255933606994174584579145268806522406374624445423085605889446383479557577767321205379047550275283856859837083996976979078163650428849161331163608996485781683475615810621238409418116649914404485602791750803585 (-487340362959284979207/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_0_15 : ReplayLeaf 85 13 := (decodeReplayLeaf 16 2897480911768517075469817606243691201944495476920897827158281380640525275779599817382030890934876961590222016743930446517200227141712195799758461924285235300997323420496454001638539537488773587784992921894947571326770602724669419958305231085437196 (-988477993506246033/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p71_0 : ChartTree 85 13 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p71_0_0)
                    (.leaf leaf_adv320B0Span4p71_0_1))
                  (.leaf leaf_adv320B0Span4p71_0_2))
                (.leaf leaf_adv320B0Span4p71_0_3))
              (.leaf leaf_adv320B0Span4p71_0_4))
            (.leaf leaf_adv320B0Span4p71_0_5))
          (.leaf leaf_adv320B0Span4p71_0_6))
        (.split 0 false
          (.leaf leaf_adv320B0Span4p71_0_7)
          (.leaf leaf_adv320B0Span4p71_0_8)))
      (.split 2 false
        (.leaf leaf_adv320B0Span4p71_0_9)
        (.split 0 false
          (.split 1 false
            (.leaf leaf_adv320B0Span4p71_0_10)
            (.split 1 true
              (.leaf leaf_adv320B0Span4p71_0_11)
              (.leaf leaf_adv320B0Span4p71_0_12)))
          (.leaf leaf_adv320B0Span4p71_0_13))))
    (.split 0 false
      (.leaf leaf_adv320B0Span4p71_0_14)
      (.leaf leaf_adv320B0Span4p71_0_15))

private theorem support_adv320B0Span4p71_0 : ∀ j, ((model_adv320B0Span4p71_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p71_0_0_valid : leaf_adv320B0Span4p71_0_0.Valid model_adv320B0Span4p71_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span4p71_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_1_valid : leaf_adv320B0Span4p71_0_1.Valid model_adv320B0Span4p71_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p71_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_2_valid : leaf_adv320B0Span4p71_0_2.Valid model_adv320B0Span4p71_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span4p71_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_3_valid : leaf_adv320B0Span4p71_0_3.Valid model_adv320B0Span4p71_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span4p71_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_4_valid : leaf_adv320B0Span4p71_0_4.Valid model_adv320B0Span4p71_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span4p71_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_5_valid : leaf_adv320B0Span4p71_0_5.Valid model_adv320B0Span4p71_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span4p71_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_6_valid : leaf_adv320B0Span4p71_0_6.Valid model_adv320B0Span4p71_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span4p71_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_7_valid : leaf_adv320B0Span4p71_0_7.Valid model_adv320B0Span4p71_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span4p71_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_8_valid : leaf_adv320B0Span4p71_0_8.Valid model_adv320B0Span4p71_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span4p71_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_9_valid : leaf_adv320B0Span4p71_0_9.Valid model_adv320B0Span4p71_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false false) leaf_adv320B0Span4p71_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_10_valid : leaf_adv320B0Span4p71_0_10.Valid model_adv320B0Span4p71_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span4p71_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_11_valid : leaf_adv320B0Span4p71_0_11.Valid model_adv320B0Span4p71_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span4p71_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_12_valid : leaf_adv320B0Span4p71_0_12.Valid model_adv320B0Span4p71_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span4p71_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_13_valid : leaf_adv320B0Span4p71_0_13.Valid model_adv320B0Span4p71_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 false true) leaf_adv320B0Span4p71_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_14_valid : leaf_adv320B0Span4p71_0_14.Valid model_adv320B0Span4p71_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span4p71_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_0_15_valid : leaf_adv320B0Span4p71_0_15.Valid model_adv320B0Span4p71_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span4p71_0_15 (by decide +kernel)

private theorem valid_adv320B0Span4p71_0 : tree_adv320B0Span4p71_0.Valid model_adv320B0Span4p71_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p71_0_0_valid,leaf_adv320B0Span4p71_0_1_valid⟩,leaf_adv320B0Span4p71_0_2_valid⟩,leaf_adv320B0Span4p71_0_3_valid⟩,leaf_adv320B0Span4p71_0_4_valid⟩,leaf_adv320B0Span4p71_0_5_valid⟩,leaf_adv320B0Span4p71_0_6_valid⟩,⟨leaf_adv320B0Span4p71_0_7_valid,leaf_adv320B0Span4p71_0_8_valid⟩⟩,⟨leaf_adv320B0Span4p71_0_9_valid,⟨⟨leaf_adv320B0Span4p71_0_10_valid,⟨leaf_adv320B0Span4p71_0_11_valid,leaf_adv320B0Span4p71_0_12_valid⟩⟩,leaf_adv320B0Span4p71_0_13_valid⟩⟩⟩,⟨leaf_adv320B0Span4p71_0_14_valid,leaf_adv320B0Span4p71_0_15_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p71_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p71_0.orders model_adv320B0Span4p71_0.signs := by
    simpa only [model_adv320B0Span4p71_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p71_0.orders model_adv320B0Span4p71_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p71_0.orders model_adv320B0Span4p71_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p71_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p71_0_0_valid
    · exact cap_adv320B0Span4p71_0_1_valid
    · exact cap_adv320B0Span4p71_0_2_valid
    · exact cap_adv320B0Span4p71_0_3_valid
    · exact cap_adv320B0Span4p71_0_4_valid
    · exact cap_adv320B0Span4p71_0_5_valid
    · exact cap_adv320B0Span4p71_0_6_valid
    · exact cap_adv320B0Span4p71_0_7_valid
    · exact cap_adv320B0Span4p71_0_8_valid
    · exact cap_adv320B0Span4p71_0_9_valid
    · exact cap_adv320B0Span4p71_0_10_valid
    · exact cap_adv320B0Span4p71_0_11_valid
    · exact cap_adv320B0Span4p71_0_12_valid
  have hExtra : model_adv320B0Span4p71_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p71_0.extra.bound := by
    simp only [model_adv320B0Span4p71_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p71_0.signs i (model_adv320B0Span4p71_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p71_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p71_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p71_0 valid_adv320B0Span4p71_0
private def cap_adv320B0Span4p71_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_1_11_valid : cap_adv320B0Span4p71_1_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_1_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p71_1_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p71_1_13_valid : cap_adv320B0Span4p71_1_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p71_1_13) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p71_1 : ChartReplay 64 47 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 31471040419051920162673670077807292383538081451173462338679607175616287948794156240302265329223176504723772136681850102159162593015112958647187023135299993765199993621074437839968453747412244868319793337315715061410389544710627481416102160719394349032191856391105642496188299782982123302842445351731339917268358215884855340953482007194231400898650984992562143187774677699221843404767723061130670063104304793194709769755344491780157656243575895973934868271539732085793263455792076334997389398656898662553334881547556114970742207125902770552161813563368472459682689644009172541809489612058622383092976526795835058563633498564589690109269920649015617302356048118709548832175133835492248726034584805848851656806388743767648461703103880167631856874464205555817331027553295786332535457470771043591897846231099895998257226863186274386411404638851804210469055611153493476720317250137116381925997642598499256376747937437323101784616968883751408488453779808736010290265919478419346948744280060852884941507832895451982975760834541028483391402354682509284245780236961763454897188669701471220416555077885074929432195795573116795889428185979605881534371558771544249028789336394505456196002905249662846741505183137926293231440001709 j.val
  caps := ![cap_adv320B0Span4p71_0_1,cap_adv320B0Span4p71_0_0,cap_adv320B0Span4p71_0_2,cap_adv320B0Span4p71_0_3,cap_adv320B0Span4p71_0_4,cap_adv320B0Span4p71_0_5,cap_adv320B0Span4p71_0_6,cap_adv320B0Span4p71_0_9,cap_adv320B0Span4p71_0_10,cap_adv320B0Span4p71_0_11,cap_adv320B0Span4p71_0_7,cap_adv320B0Span4p71_1_11,cap_adv320B0Span4p71_0_8,cap_adv320B0Span4p71_1_13]
  extra := asRow 0 0

private def leaf_adv320B0Span4p71_1_0 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3453473030741590850143975827343371068742848356561451510783264787974076603806784724349661334214556755685670757011497708420542847121014053272495576279345859687559909798372915839413923476246794585109119878831535631938968406039088638897752952416174336 (-62149951717434033/15625000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_1 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3428684713134291880007159049560363319941258770815627870319642348311438220122090816944251659848188832241447074925976483747793614759297999010716937028459259232058196330757736862828860196482374430763672403664240774685324344731061495400219942094307584 (-246815405318274207/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_2 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3353681662587483886357181154152401786916079800109490655035422779585831239091094541034940538336159542866753638304871575066180474781762867408219473929843341398573690221040574283188309913887929744584919587617481362513214494416284196604528553972269184 (-482832554439808089/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_3 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3408945098283005596730650656734706988390337767755226113048431151773841406654535184780313004237146108043711370567734470515948447609525081183121847522117921332317039098807840451433998157508277541062803048061899694216171007197660047889238830378320129 (-490788892165987767/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_4 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3228657277566653667239589257416875766001674699504545735820331277072939980430451975213089123705560427464233186190666438138095929056768036878156899238763493833908962145971077221275623396944902153459148290873898947791067216943494367363248692471574785 (-2974929228029174931/800000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_5 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3158778596111514431511905490142463099196010288754743346459570117639575212599443262480560000870885345354705792192837225473137294799224054656103457484366332369124730230679740509457782063064307731222828546853903209968296978608931069733220220692480130 (-454772196545863461/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_6 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3342606142708333370111754928458014704968165946022117059572323093541875948170830081502317768999791697848630833861154051308734055565104247398717418329888976838826583957591155851645220917852761183879273512324048529842261683132459002711214097997431048 (-962476019504142753/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_7 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3438756827075951143231595918419746751106098358658095308188679335993935126555009620380012841065130404557637840620588103762697220150814916949591449906012360971599974367661109465735592785633129263721696931361761803860886344263776246503033199324233992 (-990161834677826949/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_8 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3356543959876660949725580492462778502036698425577091494013465923976173714251439387337165462925523505798716207988608350116789135009737475988575777200992932420013002289722986605411417794824305478438626369756629607730083869837089432217464208425730176 (-773191437269241/200000000000000:ℚ) true)
private def leaf_adv320B0Span4p71_1_9 : ReplayLeaf 47 14 := (decodeReplayLeaf 16 3436111552819019545664067220209021151421533027454317383906837848564461390222696774474707913795311963423869933146534133999127661969457218185245218769456117271033468205653236023374682024865617781262315587843662317571762638755606383790885140818886788 (-494700069635815581/125000000000000000:ℚ) true)

private def tree_adv320B0Span4p71_1 : ChartTree 47 14 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p71_1_0)
                    (.leaf leaf_adv320B0Span4p71_1_1))
                  (.leaf leaf_adv320B0Span4p71_1_2))
                (.leaf leaf_adv320B0Span4p71_1_3))
              (.leaf leaf_adv320B0Span4p71_1_4))
            (.leaf leaf_adv320B0Span4p71_1_5))
          (.leaf leaf_adv320B0Span4p71_1_6))
        (.leaf leaf_adv320B0Span4p71_1_7))
      (.leaf leaf_adv320B0Span4p71_1_8))
    (.leaf leaf_adv320B0Span4p71_1_9)

private theorem support_adv320B0Span4p71_1 : ∀ j, ((model_adv320B0Span4p71_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p71_1_0_valid : leaf_adv320B0Span4p71_1_0.Valid model_adv320B0Span4p71_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span4p71_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_1_valid : leaf_adv320B0Span4p71_1_1.Valid model_adv320B0Span4p71_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p71_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_2_valid : leaf_adv320B0Span4p71_1_2.Valid model_adv320B0Span4p71_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p71_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_3_valid : leaf_adv320B0Span4p71_1_3.Valid model_adv320B0Span4p71_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p71_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_4_valid : leaf_adv320B0Span4p71_1_4.Valid model_adv320B0Span4p71_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p71_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_5_valid : leaf_adv320B0Span4p71_1_5.Valid model_adv320B0Span4p71_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p71_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_6_valid : leaf_adv320B0Span4p71_1_6.Valid model_adv320B0Span4p71_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p71_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_7_valid : leaf_adv320B0Span4p71_1_7.Valid model_adv320B0Span4p71_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p71_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_8_valid : leaf_adv320B0Span4p71_1_8.Valid model_adv320B0Span4p71_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p71_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p71_1_9_valid : leaf_adv320B0Span4p71_1_9.Valid model_adv320B0Span4p71_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p71_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p71_1_9 (by decide +kernel)

private theorem valid_adv320B0Span4p71_1 : tree_adv320B0Span4p71_1.Valid model_adv320B0Span4p71_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p71_1_0_valid,leaf_adv320B0Span4p71_1_1_valid⟩,leaf_adv320B0Span4p71_1_2_valid⟩,leaf_adv320B0Span4p71_1_3_valid⟩,leaf_adv320B0Span4p71_1_4_valid⟩,leaf_adv320B0Span4p71_1_5_valid⟩,leaf_adv320B0Span4p71_1_6_valid⟩,leaf_adv320B0Span4p71_1_7_valid⟩,leaf_adv320B0Span4p71_1_8_valid⟩,leaf_adv320B0Span4p71_1_9_valid⟩

theorem middlePrimal_replay_adv320B0Span4p71_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p71_1.orders model_adv320B0Span4p71_1.signs := by
    simpa only [model_adv320B0Span4p71_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p71_1.orders model_adv320B0Span4p71_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p71_1.orders model_adv320B0Span4p71_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p71_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p71_0_1_valid
    · exact cap_adv320B0Span4p71_0_0_valid
    · exact cap_adv320B0Span4p71_0_2_valid
    · exact cap_adv320B0Span4p71_0_3_valid
    · exact cap_adv320B0Span4p71_0_4_valid
    · exact cap_adv320B0Span4p71_0_5_valid
    · exact cap_adv320B0Span4p71_0_6_valid
    · exact cap_adv320B0Span4p71_0_9_valid
    · exact cap_adv320B0Span4p71_0_10_valid
    · exact cap_adv320B0Span4p71_0_11_valid
    · exact cap_adv320B0Span4p71_0_7_valid
    · exact cap_adv320B0Span4p71_1_11_valid
    · exact cap_adv320B0Span4p71_0_8_valid
    · exact cap_adv320B0Span4p71_1_13_valid
  have hExtra : model_adv320B0Span4p71_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p71_1.extra.bound := by
    simp only [model_adv320B0Span4p71_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p71_1.signs i (model_adv320B0Span4p71_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p71_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p71_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p71_1 valid_adv320B0Span4p71_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p71_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p71_1 p ha hb X h

#print axioms solution
