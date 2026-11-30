-- Prove2me | solution 1 for Hlawka330.b0r103
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:57:54.425128+00:00
-- url     : https://prove2.me/submissions/76ec9c05-ef46-45e9-96f5-7e954ed0608b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative67d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridRelative67d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative67d20n128[i.val]!⟩

theorem supportGridValidRelative67d20n128 : supportGridRelative67d20n128.Valid (67/47:ℚ) (67/47:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1071/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2301090193161/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (79213640023/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12301090193161/10000000000000 : ℝ) ^ (1071/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12301090193161/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1071/320:ℚ)) ⟨12301090193161, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13885362993621/10000000000000 : ℝ) ^ (1071/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13885362993621/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1071/320:ℚ)) ⟨13885362993621, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1071/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(477398351/392700000:ℚ),(33757531/15400000:ℚ),(22401/31250:ℚ),(2301090193161/10000000000000:ℚ),(79213640023/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box1030_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000759/2500000000000:ℚ),(22687/10000000:ℚ),(44609/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_0_valid : cap_relativeHlawka330Band0Box1030_0.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_0) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(466585177/5000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(466585177/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22687/10000000:ℚ),(22687/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_1_valid : cap_relativeHlawka330Band0Box1030_1.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_1) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997721747441/10000000000000:ℚ),(45371/20000000:ℚ),(40913/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_2_valid : cap_relativeHlawka330Band0Box1030_2.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_2) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(466585177/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(466585177/5000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000759/2500000000000:ℚ),(44609/100000000:ℚ),(22687/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_3_valid : cap_relativeHlawka330Band0Box1030_3.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_3) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(466585177/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(466585177/5000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997721747441/10000000000000:ℚ),(40913/10000000:ℚ),(45371/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_4_valid : cap_relativeHlawka330Band0Box1030_4.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_4) (p:=(1071/320:ℚ)) (caps:=![⟨(466585177/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(466585177/5000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976905997441/10000000000000:ℚ),(226719/100000000:ℚ),(207439/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_5_valid : cap_relativeHlawka330Band0Box1030_5.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_5) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976905997441/10000000000000:ℚ),(207439/10000000:ℚ),(226719/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_6_valid : cap_relativeHlawka330Band0Box1030_6.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_6) (p:=(1071/320:ℚ)) (caps:=![⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22687/10000000:ℚ),(115063/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_7_valid : cap_relativeHlawka330Band0Box1030_7.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_7) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115063/10000000:ℚ),(22687/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_8_valid : cap_relativeHlawka330Band0Box1030_8.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_8) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976905997441/10000000000000:ℚ),(207439/10000000:ℚ),(287467/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_9_valid : cap_relativeHlawka330Band0Box1030_9.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_9) (p:=(1071/320:ℚ)) (caps:=![⟨(1898893883/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1898893883/2000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115063/10000000:ℚ),(115063/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_10_valid : cap_relativeHlawka330Band0Box1030_10.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_10) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1030_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976905997441/10000000000000:ℚ),(287467/25000000:ℚ),(207439/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1030_11_valid : cap_relativeHlawka330Band0Box1030_11.Valid (1071/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1030_11) (p:=(1071/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(1898893883/2000000000000:ℚ)⟩,⟨(96600742943/10000000000000:ℚ),(96600742943/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box1030 : ChartReplay 128 76 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 95858605429736866282727500413894418985545914384384632097536662565725168886377974635748077177484979366866302649567472586380441639552849593431943810906583611651915087931718334249085889424462573821721503576946645782054513820332537245933009651562783876592438180286647912464460054916076630782774782981811152365649712221958409678176449277350986623956057269117825730350629463444481739933209324815281044181148970630543054993095510794547411567659680138037629805223824380800963014530158105666814976347594759925045844007987228608093608669959262496941163634020600280480828028502758668091445372728534750314770889946224888084623184402150779229667830352855391921654435531891021935123387946578151764503778047766942884181667853229120979889361370724804898208337784807191384617234361346861217220465279770003628977852600219635548240135167909074815600737059513119100668311304061871757677527457085638178955071650520735873694232770657438432198210569023109831656606471782719787321899187130442013871962378205720570695767940876010710900471548494653850894274096535080612313264666085006327958156628117364626274926538037116851675195552253617160306375279924726389221815678282665246586838432722073338688242603997484303827108429530408297862167350282759726703879297208304697664651206794106395568445745587428460495369891408606243349617192840560160515203157457447574794092724237066047480201375335779914278923176213371262165981893884095939344316344748123791956806996469315900892675083595702558905479481417665113263729574692078752634788170347226116799833539930987649970998874556441714120395574230396222909665942426973044395677166881679105938013604435920942954575361022514703155752529797282637131672652806612415324547437063013289705182550601985696198770492852085248121573856596197413050458842496326864848105207454087809780136833593378721302589549311959009979454091833909971450791190938105694368197479910322530021917110049764634129348001034103828183151091175925429817167847597971420044678810507738155563880 j.val
  caps := ![cap_relativeHlawka330Band0Box1030_0,cap_relativeHlawka330Band0Box1030_1,cap_relativeHlawka330Band0Box1030_2,cap_relativeHlawka330Band0Box1030_3,cap_relativeHlawka330Band0Box1030_4,cap_relativeHlawka330Band0Box1030_5,cap_relativeHlawka330Band0Box1030_6,cap_relativeHlawka330Band0Box1030_7,cap_relativeHlawka330Band0Box1030_8,cap_relativeHlawka330Band0Box1030_9,cap_relativeHlawka330Band0Box1030_10,cap_relativeHlawka330Band0Box1030_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box1030_0 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3728202153859987889716880222989778012668492167602527248642934816213490316060907024986455504924503390384680341275565004386254726115874907784078012001377631428754472830571994684566099576999016775923225292315901173912107623585223668400756339995570307 (-87826146522864263264043/20453125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_1 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3728125966585705849946983530326252368313630026427792518291381142876183522033457856391158686644282163385117580168156208389059588117064749949288115956406850915533787060547862739599601880589518404642426680977734855609106740641602193440602269354361090 (-43912177241077957815573/10226562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_2 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3728019747199544338395421145187525292727778445125410612700541176317110010632462212254180471354025607209865308267102910213479331741383751200889506624359592951735366147018744016547109504224253933581530973787345000162537411191574213507579684532846850 (-175643702139700950262077/40906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_3 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3728145319455720434358103280290861948799366936901305311717650514820826964052860148026945361727226403991155715621173969395897421119699828183780438671820143690697895383353232545138167380419457406602979772855150304600457815854888483013227025914462466 (-175649616028873197233223/40906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_4 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3721690811719349117041919151985903978211919523942915329493545299669849518621516111133985987241458720145535638564573428580597156647855277486604175662517843247408945328818602535188118615774801409883950997896236638715109612100605167631819693235175681 (-21918189638851875471849/5113281250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_5 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3728065407470251148861178322188245908260104618826080691791068924085238500819753541312919357548509937699229334835591777570519044949326658480503901304341772635435698731621440825143734258346422988016624239606895049923847528197889937101411938933211393 (-10977865901749323865623/2556640625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_6 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3727176842453206662706263833769123459481588386889625824952752102129745540473937385309991115045682615244451447273060504471761981666368388883060327324880433349076412519134413067930553109358358167572116576341519117467866891218457078074203014965870722 (-87801993632285394209271/20453125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_7 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3726977140630328250518155455466709276938264450706222235046466873405881813553418092723464028582144597463768794730020048849271215696986954526940491033923677826725880785635887805848291742998435895782632393631998820473213175467707857037573414144770311 (-43898645991978128571867/10226562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_8 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3727330727723790529244813790135196371346839804100166000135665192725591363374294879924486607961254281564028894197330853999141228836052170749749606468134944155403891471270636267459572668938126530193415331336930757514250360523030730991301290299703424 (-87805619434417003628109/20453125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_9 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3723066219930787494131527769623438710879685333377652579427257973017142071349119114756126264621886211618352111812024231221278439561542304592862612572485075958875848325849603604676887734679004686330963640307791208550002252455419048051645559222489216 (-175410318708090932471283/40906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_10 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3726829819186452182385451430778603033571059346281352936788431538353885250413360652112870945200092081346646427956030795545936774612790451635281560355370704175100211311906748970312100492922542666656405648203539659364450333191946062332383608685686912 (-175587637654768240965033/40906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_11 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3726557550612753231135655224899471391995968415665183117875624232110069936250150165543312459538689582697790625909310768150290449663363544808995767755561734327460189638185338994547825838370831999722995624499374263528872525535293739118240882260217984 (-175574810439180439789857/40906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1030_12 : ReplayLeaf 76 12 := (decodeReplayLeaf 16 3724736427311567453623364599631768799263206155294153651696467431036336618242656520572609607553954989332440105322682975533022827428465657960628638412034517352851223887337960836562395008555270415649336898702418024565478034797099540436456772218978570 (-175489007326380706171491/40906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box1030 : ChartTree 76 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box1030_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box1030_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band0Box1030_2)
                    (.leaf leaf_relativeHlawka330Band0Box1030_3))))
              (.leaf leaf_relativeHlawka330Band0Box1030_4))
            (.leaf leaf_relativeHlawka330Band0Box1030_5))
          (.leaf leaf_relativeHlawka330Band0Box1030_6))
        (.leaf leaf_relativeHlawka330Band0Box1030_7))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box1030_8)
            (.leaf leaf_relativeHlawka330Band0Box1030_9))
          (.leaf leaf_relativeHlawka330Band0Box1030_10))
        (.leaf leaf_relativeHlawka330Band0Box1030_11)))
    (.leaf leaf_relativeHlawka330Band0Box1030_12)

private def supportIndex_relativeHlawka330Band0Box1030 {n : ℕ} (start : ℕ) (h : start+n≤76)
    (j : Fin n) : Fin 76 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box1030_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box1030.support (supportIndex_relativeHlawka330Band0Box1030 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1030_through76 : ∀ j : Fin 12, ((model_relativeHlawka330Band0Box1030.support (supportIndex_relativeHlawka330Band0Box1030 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1030 : ∀ j, ((model_relativeHlawka330Band0Box1030.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1030 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1030_through64 a
    rwa [hEq] at hValid
  by_cases ht76 : j.val<76
  · let a : Fin 12 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1030 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1030_through76 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box1030_0_valid : leaf_relativeHlawka330Band0Box1030_0.Valid model_relativeHlawka330Band0Box1030 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box1030_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_1_valid : leaf_relativeHlawka330Band0Box1030_1.Valid model_relativeHlawka330Band0Box1030 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box1030_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_2_valid : leaf_relativeHlawka330Band0Box1030_2.Valid model_relativeHlawka330Band0Box1030 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box1030_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_3_valid : leaf_relativeHlawka330Band0Box1030_3.Valid model_relativeHlawka330Band0Box1030 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box1030_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_4_valid : leaf_relativeHlawka330Band0Box1030_4.Valid model_relativeHlawka330Band0Box1030 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box1030_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_5_valid : leaf_relativeHlawka330Band0Box1030_5.Valid model_relativeHlawka330Band0Box1030 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box1030_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_6_valid : leaf_relativeHlawka330Band0Box1030_6.Valid model_relativeHlawka330Band0Box1030 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box1030_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_7_valid : leaf_relativeHlawka330Band0Box1030_7.Valid model_relativeHlawka330Band0Box1030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box1030_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_8_valid : leaf_relativeHlawka330Band0Box1030_8.Valid model_relativeHlawka330Band0Box1030 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box1030_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_9_valid : leaf_relativeHlawka330Band0Box1030_9.Valid model_relativeHlawka330Band0Box1030 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box1030_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_10_valid : leaf_relativeHlawka330Band0Box1030_10.Valid model_relativeHlawka330Band0Box1030 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box1030_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_11_valid : leaf_relativeHlawka330Band0Box1030_11.Valid model_relativeHlawka330Band0Box1030 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box1030_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1030_12_valid : leaf_relativeHlawka330Band0Box1030_12.Valid model_relativeHlawka330Band0Box1030 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1030) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band0Box1030_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box1030 : tree_relativeHlawka330Band0Box1030.Valid model_relativeHlawka330Band0Box1030 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box1030_0_valid,⟨leaf_relativeHlawka330Band0Box1030_1_valid,⟨leaf_relativeHlawka330Band0Box1030_2_valid,leaf_relativeHlawka330Band0Box1030_3_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box1030_4_valid⟩,leaf_relativeHlawka330Band0Box1030_5_valid⟩,leaf_relativeHlawka330Band0Box1030_6_valid⟩,leaf_relativeHlawka330Band0Box1030_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box1030_8_valid,leaf_relativeHlawka330Band0Box1030_9_valid⟩,leaf_relativeHlawka330Band0Box1030_10_valid⟩,leaf_relativeHlawka330Band0Box1030_11_valid⟩⟩,leaf_relativeHlawka330Band0Box1030_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box1030 (p : ℝ) (hpa : (1071/320 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (477398351/392700000 : ℝ) (33757531/15400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box1030.orders model_relativeHlawka330Band0Box1030.signs := by
    simpa only [model_relativeHlawka330Band0Box1030,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box1030.orders model_relativeHlawka330Band0Box1030.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box1030.orders model_relativeHlawka330Band0Box1030.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box1030.caps j).Valid (1071/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box1030_0_valid
    · exact cap_relativeHlawka330Band0Box1030_1_valid
    · exact cap_relativeHlawka330Band0Box1030_2_valid
    · exact cap_relativeHlawka330Band0Box1030_3_valid
    · exact cap_relativeHlawka330Band0Box1030_4_valid
    · exact cap_relativeHlawka330Band0Box1030_5_valid
    · exact cap_relativeHlawka330Band0Box1030_6_valid
    · exact cap_relativeHlawka330Band0Box1030_7_valid
    · exact cap_relativeHlawka330Band0Box1030_8_valid
    · exact cap_relativeHlawka330Band0Box1030_9_valid
    · exact cap_relativeHlawka330Band0Box1030_10_valid
    · exact cap_relativeHlawka330Band0Box1030_11_valid
  have hExtra : model_relativeHlawka330Band0Box1030.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box1030.extra.bound := by
    simp only [model_relativeHlawka330Band0Box1030,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box1030.signs i (model_relativeHlawka330Band0Box1030.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box1030 p (1071/320 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box1030,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box1030 valid_relativeHlawka330Band0Box1030
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1071/320 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (477398351/392700000 : ℝ) (33757531/15400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box1030 p ha hb X h he ht

#print axioms solution
