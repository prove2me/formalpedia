-- Prove2me | solution 1 for Hlawka330.advB0Span2p121
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:41:24.521598+00:00
-- url     : https://prove2.me/submissions/becd2a0a-fd30-4c08-aa3b-7cc195646ab3

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p121_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_0_valid : cap_adv330B0Span2p121_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_1_valid : cap_adv330B0Span2p121_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_2_valid : cap_adv330B0Span2p121_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_3_valid : cap_adv330B0Span2p121_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_4_valid : cap_adv330B0Span2p121_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_5_valid : cap_adv330B0Span2p121_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_6_valid : cap_adv330B0Span2p121_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_7_valid : cap_adv330B0Span2p121_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_8_valid : cap_adv330B0Span2p121_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_9_valid : cap_adv330B0Span2p121_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_10_valid : cap_adv330B0Span2p121_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_11_valid : cap_adv330B0Span2p121_0_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_11) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p121_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p121_0_12_valid : cap_adv330B0Span2p121_0_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p121_0_12) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p121_0 : ChartReplay 64 69 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3366388168874390669947065265495867031292175895448132304728803598187825958740363231309282706043845481319482838471598864681042281423573871704851040249579994856791108681028317263687513161139625098064449993020944081758522345530664129253344483201647987595959157813729402348165599731151909662623119421491325076693160786863172372856907308864037637225980940444910870700532721333048989862123918804832982885206476482235439311647315639967360881600915647449984631280002531195912753375892423708945243252097924297184520432032786763611772983492968996279125493688412321565225068193627961555569672269202065485784580027619880112924814827133496486972772549225051957912553991451751030360816412110233063935070740211821320598402325971172206676800899477193578672025934484821825967731598950050230204215589633143392719712568965441020136023171784195957681985075191862160622517920814242929987695884827278005765073950330033084626462784783298269479312568619109880833973895463070840931639138487248410055081681796693157556343369699594886700403089238419111502863790355981472232171786244843542448418535080947082009200665193618243793483737421655432866878261352357955106609805614334201557277476259276457233507277229352280122148346833135943654913257227546824692454077540798831586733042382986658240463219983577334100026648468775064929937795209634165537430884036525681278956197995389618958712046220800909375826591820015065663719168594729796595456095242991663479411602421698982358596445932698505889759216048061875351324572135844883842268872899368978758326828685778989887637106399719955027931173577463571171072337562282893516939200458986643048366437406054987373020451799832888278768242310549836265863666306391015176213926808202096468925664404311661526094352371386506101831566250607454002948542107200709285561132571004582553899 j.val
  caps := ![cap_adv330B0Span2p121_0_0,cap_adv330B0Span2p121_0_1,cap_adv330B0Span2p121_0_2,cap_adv330B0Span2p121_0_3,cap_adv330B0Span2p121_0_4,cap_adv330B0Span2p121_0_5,cap_adv330B0Span2p121_0_6,cap_adv330B0Span2p121_0_7,cap_adv330B0Span2p121_0_8,cap_adv330B0Span2p121_0_9,cap_adv330B0Span2p121_0_10,cap_adv330B0Span2p121_0_11,cap_adv330B0Span2p121_0_12]
  extra := asRow 0 0

private def leaf_adv330B0Span2p121_0_0 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3641595872604302411632295138597141198578697935722162802666833121755415413634106118159833329162088248291915172605578045227422089608217439561910329201409463128041296539877704413455355450849979295862942608996019342242910030759331924182822494981132418 (-2097135292147929057/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_1 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3635775789975516522132046828079639546307291240563168199971511163199190337274769404566364489260682819246541976135534508749786984715304632073981825086997862584611424872213725246764746026211642695336928078751927990196299200506334601219433082815815810 (-2093783591623876767/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_2 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3599188603157755874365446322679162275776652654404298415163985970950434928904596353539096408139045293130523365098532580387095083432891117100198841827681189841419482534481226637822278890984415526007239499956876238009849450717179496542888262068363394 (-259089207349090977/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_3 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3600537365358394027232664091364370258474674155909984444971759381753278974957182828925050516149881697141026659806202191826118065998937099398041829291962890250329576751153138897796379127134960786456906558459567645626014996271540422138454838803923074 (-129593147827319901/31250000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_4 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3599000153609232402429932778860968471108678294604087347365587638726705052992453406082898761984473369512702067251695733206952272229238352415299982249736330679276470151602593528664256038290894620216849992753946315483603665529719440103067252282196098 (-10363025719865067/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_5 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3612257807258474788857185470591097968005270733117585126908131896759868573737896775153298205856274800056145824813820613623882347519823221768826698107252501790170714256356983722744385773178314300633268519278290781747959716106054533410196994559225984 (-41604799616327973/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_6 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3619435846654676060559960739511485895219558000691844183675369588466132284123211091477811770480223884129338266595042585098963916497735833530513248476931959862919252786994380603187054913528763745176480654478836303359827587463713938212640675571110018 (-26054671111958426847/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_7 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3608382596901853717742230141742220728218951653831483009814039256168461988801719566980083209719136046086481755986173990391553065631930773300678747406884416007173598800011922056742588966934675836038050942503864202329283340162611672595734695145869442 (-10390041639533877/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_8 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3520839407524485616485112330814154896002622336972580832263039394210872974833904518414265281155310768028232260428991826992116157400272217541249267074108136100377108465907930566620523901068574117299604188257994650427962379500462332018390607358042242 (-1013796832592257431/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_9 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3528574799158322747987807928378452257624351046946776357593743460978564431787538781095113769782956603793654318431940050699991299701976543727275363312216081294984126997149395416345136912860236862007156185978744164310675997885427952439764395614261378 (-10160241735180933/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_10 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3517182756969061988559707087701294361932580372088720228287301291894073335632992937573697503075043933966597323186570133473074290426616179813297555449481888193636469666835348571308816211421576627241878159708097261602912117519873482799897805724283010 (-1012743918631949931/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_11 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3520094569474788101748088344624811583997039464384293785947646922452621957180822754175247033215315292631637389673334102655802474320330885770634394091219854977174755571683052667183709922459133553744190398739002897851772610543674407151362791071629442 (-101358234405061763463/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_12 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3560263652154917814660532831955285787471780775654266623658055402406125379885697592050873728334321463938810566967911815612640197931226224227886023449613359798773435268065842856950278222025685571648437648584197360459781642869065932503578315899912322 (-1025148693259734969/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_13 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3583375380883249841310625650898743156544394632403852156911426846391026276829702818146421704259914184932797529320627514267721862904230139318105538878106444915073961734010879371845151904105883416624686038700658890361212280330110864392763217957253250 (-2063607053464168833/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_14 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3441470526621613500538411956735448670942974256142084171040784821701017065793416785105662855461456966975668218640859345460858404999952225339487841378969496897711485068977761178350603393311344851060212822461210204313535957224032053619019692798111874 (-9909432041996793/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_15 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3459242478135777594963320676156924565826705039921366858550072752311806921800152655560561766162636058925823956956264424124111119942687099392087822469474611603432905500956601622886232218982398996267581371272803513442290129755792949639572024516214914 (-1992120999182253621/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p121_0_16 : ReplayLeaf 69 13 := (decodeReplayLeaf 16 3431588867842193860955820697867917430558059602834759537585513390820274720130650115560497780647733638620765694533323383928335379315285988135452293409756550397358622132361982648625718173579108439807771227375459041054740162073760387870033081304215682 (-395239148617814152401/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p121_0 : ChartTree 69 13 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.split 0 true
                (.split 1 true
                  (.split 2 true
                    (.split 2 false
                      (.split 1 false
                        (.split 0 false
                          (.split 0 true
                            (.split 2 true
                              (.split 1 true
                                (.split 1 false
                                  (.leaf leaf_adv330B0Span2p121_0_0)
                                  (.leaf leaf_adv330B0Span2p121_0_1))
                                (.leaf leaf_adv330B0Span2p121_0_2))
                              (.leaf leaf_adv330B0Span2p121_0_3))
                            (.leaf leaf_adv330B0Span2p121_0_4))
                          (.leaf leaf_adv330B0Span2p121_0_5))
                        (.leaf leaf_adv330B0Span2p121_0_6))
                      (.leaf leaf_adv330B0Span2p121_0_7))
                    (.leaf leaf_adv330B0Span2p121_0_8))
                  (.leaf leaf_adv330B0Span2p121_0_9))
                (.leaf leaf_adv330B0Span2p121_0_10))
              (.leaf leaf_adv330B0Span2p121_0_11))
            (.leaf leaf_adv330B0Span2p121_0_12))
          (.leaf leaf_adv330B0Span2p121_0_13))
        (.leaf leaf_adv330B0Span2p121_0_14))
      (.leaf leaf_adv330B0Span2p121_0_15))
    (.leaf leaf_adv330B0Span2p121_0_16)

private theorem support_adv330B0Span2p121_0 : ∀ j, ((model_adv330B0Span2p121_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p121_0_0_valid : leaf_adv330B0Span2p121_0_0.Valid model_adv330B0Span2p121_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p121_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_1_valid : leaf_adv330B0Span2p121_0_1.Valid model_adv330B0Span2p121_0 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p121_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_2_valid : leaf_adv330B0Span2p121_0_2.Valid model_adv330B0Span2p121_0 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p121_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_3_valid : leaf_adv330B0Span2p121_0_3.Valid model_adv330B0Span2p121_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p121_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_4_valid : leaf_adv330B0Span2p121_0_4.Valid model_adv330B0Span2p121_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p121_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_5_valid : leaf_adv330B0Span2p121_0_5.Valid model_adv330B0Span2p121_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p121_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_6_valid : leaf_adv330B0Span2p121_0_6.Valid model_adv330B0Span2p121_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p121_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_7_valid : leaf_adv330B0Span2p121_0_7.Valid model_adv330B0Span2p121_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p121_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_8_valid : leaf_adv330B0Span2p121_0_8.Valid model_adv330B0Span2p121_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p121_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_9_valid : leaf_adv330B0Span2p121_0_9.Valid model_adv330B0Span2p121_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p121_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_10_valid : leaf_adv330B0Span2p121_0_10.Valid model_adv330B0Span2p121_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p121_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_11_valid : leaf_adv330B0Span2p121_0_11.Valid model_adv330B0Span2p121_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv330B0Span2p121_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_12_valid : leaf_adv330B0Span2p121_0_12.Valid model_adv330B0Span2p121_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p121_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_13_valid : leaf_adv330B0Span2p121_0_13.Valid model_adv330B0Span2p121_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p121_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_14_valid : leaf_adv330B0Span2p121_0_14.Valid model_adv330B0Span2p121_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p121_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_15_valid : leaf_adv330B0Span2p121_0_15.Valid model_adv330B0Span2p121_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p121_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p121_0_16_valid : leaf_adv330B0Span2p121_0_16.Valid model_adv330B0Span2p121_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p121_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p121_0_16 (by decide +kernel)

private theorem valid_adv330B0Span2p121_0 : tree_adv330B0Span2p121_0.Valid model_adv330B0Span2p121_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p121_0_0_valid,leaf_adv330B0Span2p121_0_1_valid⟩,leaf_adv330B0Span2p121_0_2_valid⟩,leaf_adv330B0Span2p121_0_3_valid⟩,leaf_adv330B0Span2p121_0_4_valid⟩,leaf_adv330B0Span2p121_0_5_valid⟩,leaf_adv330B0Span2p121_0_6_valid⟩,leaf_adv330B0Span2p121_0_7_valid⟩,leaf_adv330B0Span2p121_0_8_valid⟩,leaf_adv330B0Span2p121_0_9_valid⟩,leaf_adv330B0Span2p121_0_10_valid⟩,leaf_adv330B0Span2p121_0_11_valid⟩,leaf_adv330B0Span2p121_0_12_valid⟩,leaf_adv330B0Span2p121_0_13_valid⟩,leaf_adv330B0Span2p121_0_14_valid⟩,leaf_adv330B0Span2p121_0_15_valid⟩,leaf_adv330B0Span2p121_0_16_valid⟩

theorem middlePrimal_replay_adv330B0Span2p121_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p121_0.orders model_adv330B0Span2p121_0.signs := by
    simpa only [model_adv330B0Span2p121_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p121_0.orders model_adv330B0Span2p121_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p121_0.orders model_adv330B0Span2p121_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p121_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p121_0_0_valid
    · exact cap_adv330B0Span2p121_0_1_valid
    · exact cap_adv330B0Span2p121_0_2_valid
    · exact cap_adv330B0Span2p121_0_3_valid
    · exact cap_adv330B0Span2p121_0_4_valid
    · exact cap_adv330B0Span2p121_0_5_valid
    · exact cap_adv330B0Span2p121_0_6_valid
    · exact cap_adv330B0Span2p121_0_7_valid
    · exact cap_adv330B0Span2p121_0_8_valid
    · exact cap_adv330B0Span2p121_0_9_valid
    · exact cap_adv330B0Span2p121_0_10_valid
    · exact cap_adv330B0Span2p121_0_11_valid
    · exact cap_adv330B0Span2p121_0_12_valid
  have hExtra : model_adv330B0Span2p121_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p121_0.extra.bound := by
    simp only [model_adv330B0Span2p121_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p121_0.signs i (model_adv330B0Span2p121_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p121_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p121_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p121_0 valid_adv330B0Span2p121_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p121_0 p ha hb X h

#print axioms solution
