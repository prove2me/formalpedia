-- Prove2me | solution 1 for Hlawka330.advB1Span1p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:15:29.962132+00:00
-- url     : https://prove2.me/submissions/885194d7-d347-490b-b080-365bb1b9873d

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
private def cap_adv330B1Span1p12_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_0_valid : cap_adv330B1Span1p12_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_1_valid : cap_adv330B1Span1p12_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_2_valid : cap_adv330B1Span1p12_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_3_valid : cap_adv330B1Span1p12_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_4_valid : cap_adv330B1Span1p12_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_5_valid : cap_adv330B1Span1p12_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_6_valid : cap_adv330B1Span1p12_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_7_valid : cap_adv330B1Span1p12_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_8_valid : cap_adv330B1Span1p12_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_9_valid : cap_adv330B1Span1p12_0_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_9) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_10_valid : cap_adv330B1Span1p12_0_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p12_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p12_0_11_valid : cap_adv330B1Span1p12_0_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p12_0_11) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span1p12_0 : ChartReplay 64 69 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span1N64 (by decide) (27/19:ℚ) 2286299777827160844174373159984068533670572255243166896074979297294117107550921250179952778802450747374896416858795680779769037165489200056998251485442173085902164308573013762472774557671936274721964679504882544130313700440894184052314657354831438583576681901733381735282949369397495691431473946454005161429536492189794251782221600432768267544065747307660894637458315098289533627942622862865206154907482127216718057599120148011391502299117947606957419244149377635335606990546045825119941665886583155592404662700447262584480431108757641247633990406411848372777573720178947160467415505367910951798532694583330874442725444998390789289308927836766080194040128782341371785623928985557160375398706569827310205512357044688476538866885053757497027653839377613457909182635377455058043099546325028312611536253890464354939014674034610547418964159530269320203693846223522878709743922994509722996409451278088760809743928526454348927503016380868554376391546296928496973065538742560786099424063430494393618472666832267272933632078553327462888643302093336090966920806837062241276238735379317179719354099746012386155636743351219798493382695292226795529901517396072953570390753526267467093587820958164270015254894429947096482352493762888582475564182679648212820900109886098061769980674639459762997674912791830735873320410183866678078436131428547898891606586987248883727461270402072063309611149789828566268011568908285699967831435016626754993987567121425860585388171789844455798616439488841262450075679172360355652840090064720757531401371607827716108334186042879173317906325341257786165008416751613522407647916122015691751474388560534328955280072541269526482503597831291293306421360181584471478132832295159486448108800358005451885799847320364700030159756619250745638366235058601398271789399619149736486471 j.val
  caps := ![cap_adv330B1Span1p12_0_0,cap_adv330B1Span1p12_0_1,cap_adv330B1Span1p12_0_2,cap_adv330B1Span1p12_0_3,cap_adv330B1Span1p12_0_4,cap_adv330B1Span1p12_0_5,cap_adv330B1Span1p12_0_6,cap_adv330B1Span1p12_0_7,cap_adv330B1Span1p12_0_8,cap_adv330B1Span1p12_0_9,cap_adv330B1Span1p12_0_10,cap_adv330B1Span1p12_0_11]
  extra := asRow 0 0

private def leaf_adv330B1Span1p12_0_0 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3734752826867007971045590447337750790193965645564989051731995951288448819689843689903362568026172976934016786672795216024681231484093839063163188828716795023830148485918475096411851724004041529280652964942742504196088319224649292223528531469250690 (-268847857738581903/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_1 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3693009597889022304434602070346251151656496777097366197263039404897011638534922062582410740868924071382419760115292440972713059519754030058448221982458278441035149362695918769107419573010987587768344952727353872146335020118352142455545052729233536 (-8506974481788759/2000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_2 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3613599041895944884324203160276588686136014494561485694065277707692055082581562911692328997909718318019310689442679478328463287997801744822971593196551004909420566499370535571003758708217853365892491123922078933980518440429521026720282184203759746 (-1040506191549180813/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_3 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3715964810606701942860765636155979127903394078433539612665767534718126041087309995820980144489044135597318382069158757580618486891616912235160072136277383691794423336841717263553791816873837906130542065732165977146578928147157583017273534303289474 (-1069981570566266979/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_4 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3710641260630782649929656084435016228640602245681222416911609553151716283566825191977741582105331807379042556805288429011715243592275085827500270750429352400805950144755301216216538123937810549694636113670862049704394930493854633393350095515418754 (-1068448690190317713/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_5 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3626722866411763911605233408373394481760819647386388857510567859709098367217474750048574483559582522758079730047851386694941540990390563914671143615058156207639033596607787226922274700609513342958658366705359336777324336947883561427199502353911938 (-261071275773495801/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_6 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3715661311762280593159102979193903970999719685373019734404080090487277688836262582500610694568416035424227940428358863855420397692601609403209006828473687123758201170908536769431203874094275771897703706643751435164983410103115203771351422909014146 (-10698941739426609/2500000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_7 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3637634134341642120728439864373697711102989830709141374136022864989557661606847800873196875587715585640949212193556214108400803763023551340215087101142212814188146302599347977222495886373167359563530856222767041439340023738212533696638824652345474 (-1047426897561129273/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_8 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3530846925076326268145963881188095909771566270010702285225348293089054481527659243616306742586450164204662548458841632549552683651598432456778630045053740893599619726279789445706329008256796329080505121788372352016895320327395612796499509116063874 (-20333568327101481/5000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_9 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3676967996120190745863060307387630425358071125335571864895483984553604631282557814658867433030907956276288859406622485522007964651086212197365879433893236732767725107662291045159721050535846578809216506906984303908013889769645618903905407545471106 (-1058752769539023213/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_10 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3647173354114230196723763131717537823534675893890591891554206102450679679568872135499891280798457171377014009638203293747091371511311979609781180970014767846990819536763998196854028841186873524684976171325550146563053846367012441984373775429034114 (-262543412315875437/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_11 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3643901208359814440823465750198236861950944996921832707009148537933843547108335410110371624646913262455245964593783698162490695014817830774662565872315392108587325758312416349130615274145399839889398877273778432052923635166644014262345432139956354 (-524615728762694067/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_12 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3728834573353856502228071318251535819989790634564005772139801947425977977973644439466407377234179722436820337732568560620710382125944095995485347507596337278429949570671766747446426467822977833054905750192937589518240013766931357623179714995331202 (-536843661553032033/125000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_13 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3571611648983217994868347478179213395535792627357535878562231710813953077246566374732626520852788595973250369218023485008623728119104196124986750876664491107656548300603308746590425348989128499521059714359572165877962959238307580948589194785026178 (-2112298428699245978481/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p12_0_14 : ReplayLeaf 69 12 := (decodeReplayLeaf 16 3532510985381300535851413450068789683242132046604074761047419413346889688046419856993168628847295137882549667851556185535923270532435459507427914053278372651746913048024149419088963928880531084769433981573695264608636352235943202983382244005617794 (-101715758385440871/25000000000000000:ℚ) true)

private def tree_adv330B1Span1p12_0 : ChartTree 69 12 :=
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
                      (.split 0 true
                        (.split 0 false
                          (.leaf leaf_adv330B1Span1p12_0_0)
                          (.leaf leaf_adv330B1Span1p12_0_1))
                        (.leaf leaf_adv330B1Span1p12_0_2))
                      (.leaf leaf_adv330B1Span1p12_0_3))
                    (.leaf leaf_adv330B1Span1p12_0_4))
                  (.leaf leaf_adv330B1Span1p12_0_5))
                (.leaf leaf_adv330B1Span1p12_0_6))
              (.leaf leaf_adv330B1Span1p12_0_7))
            (.leaf leaf_adv330B1Span1p12_0_8))
          (.leaf leaf_adv330B1Span1p12_0_9))
        (.leaf leaf_adv330B1Span1p12_0_10))
      (.leaf leaf_adv330B1Span1p12_0_11))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B1Span1p12_0_12)
        (.leaf leaf_adv330B1Span1p12_0_13))
      (.leaf leaf_adv330B1Span1p12_0_14))

private theorem support_adv330B1Span1p12_0 : ∀ j, ((model_adv330B1Span1p12_0.support j).witness).Valid supportGridAdverse375BLower330B1Span1N64 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span1p12_0_0_valid : leaf_adv330B1Span1p12_0_0.Valid model_adv330B1Span1p12_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span1p12_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_1_valid : leaf_adv330B1Span1p12_0_1.Valid model_adv330B1Span1p12_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p12_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_2_valid : leaf_adv330B1Span1p12_0_2.Valid model_adv330B1Span1p12_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B1Span1p12_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_3_valid : leaf_adv330B1Span1p12_0_3.Valid model_adv330B1Span1p12_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B1Span1p12_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_4_valid : leaf_adv330B1Span1p12_0_4.Valid model_adv330B1Span1p12_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv330B1Span1p12_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_5_valid : leaf_adv330B1Span1p12_0_5.Valid model_adv330B1Span1p12_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv330B1Span1p12_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_6_valid : leaf_adv330B1Span1p12_0_6.Valid model_adv330B1Span1p12_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span1p12_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_7_valid : leaf_adv330B1Span1p12_0_7.Valid model_adv330B1Span1p12_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p12_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_8_valid : leaf_adv330B1Span1p12_0_8.Valid model_adv330B1Span1p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B1Span1p12_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_9_valid : leaf_adv330B1Span1p12_0_9.Valid model_adv330B1Span1p12_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B1Span1p12_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_10_valid : leaf_adv330B1Span1p12_0_10.Valid model_adv330B1Span1p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B1Span1p12_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_11_valid : leaf_adv330B1Span1p12_0_11.Valid model_adv330B1Span1p12_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span1p12_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_12_valid : leaf_adv330B1Span1p12_0_12.Valid model_adv330B1Span1p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv330B1Span1p12_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_13_valid : leaf_adv330B1Span1p12_0_13.Valid model_adv330B1Span1p12_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv330B1Span1p12_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span1p12_0_14_valid : leaf_adv330B1Span1p12_0_14.Valid model_adv330B1Span1p12_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p12_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv330B1Span1p12_0_14 (by decide +kernel)

private theorem valid_adv330B1Span1p12_0 : tree_adv330B1Span1p12_0.Valid model_adv330B1Span1p12_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span1p12_0_0_valid,leaf_adv330B1Span1p12_0_1_valid⟩,leaf_adv330B1Span1p12_0_2_valid⟩,leaf_adv330B1Span1p12_0_3_valid⟩,leaf_adv330B1Span1p12_0_4_valid⟩,leaf_adv330B1Span1p12_0_5_valid⟩,leaf_adv330B1Span1p12_0_6_valid⟩,leaf_adv330B1Span1p12_0_7_valid⟩,leaf_adv330B1Span1p12_0_8_valid⟩,leaf_adv330B1Span1p12_0_9_valid⟩,leaf_adv330B1Span1p12_0_10_valid⟩,leaf_adv330B1Span1p12_0_11_valid⟩,⟨⟨leaf_adv330B1Span1p12_0_12_valid,leaf_adv330B1Span1p12_0_13_valid⟩,leaf_adv330B1Span1p12_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span1p12_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span1p12_0.orders model_adv330B1Span1p12_0.signs := by
    simpa only [model_adv330B1Span1p12_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span1p12_0.orders model_adv330B1Span1p12_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span1p12_0.orders model_adv330B1Span1p12_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span1p12_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span1p12_0_0_valid
    · exact cap_adv330B1Span1p12_0_1_valid
    · exact cap_adv330B1Span1p12_0_2_valid
    · exact cap_adv330B1Span1p12_0_3_valid
    · exact cap_adv330B1Span1p12_0_4_valid
    · exact cap_adv330B1Span1p12_0_5_valid
    · exact cap_adv330B1Span1p12_0_6_valid
    · exact cap_adv330B1Span1p12_0_7_valid
    · exact cap_adv330B1Span1p12_0_8_valid
    · exact cap_adv330B1Span1p12_0_9_valid
    · exact cap_adv330B1Span1p12_0_10_valid
    · exact cap_adv330B1Span1p12_0_11_valid
  have hExtra : model_adv330B1Span1p12_0.extra.eval (chartPoint p X)≤model_adv330B1Span1p12_0.extra.bound := by
    simp only [model_adv330B1Span1p12_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span1p12_0.signs i (model_adv330B1Span1p12_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span1p12_0 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridAdverse375BLower330B1Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span1N64,support_adv330B1Span1p12_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span1p12_0 valid_adv330B1Span1p12_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span1p12_0 p ha hb X h

#print axioms solution
