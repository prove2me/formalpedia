-- Prove2me | solution 1 for Hlawka330.b0r91
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:55:08.503939+00:00
-- url     : https://prove2.me/submissions/97f17ffc-58a4-4f77-b98b-a9b71ee5ea1c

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (267/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (461649685477/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1589923483957/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2461649685477/2000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2461649685477/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(267/80:ℚ)) ⟨2461649685477, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6949085955671/5000000000000 : ℝ) ^ (267/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6949085955671/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(267/80:ℚ)) ⟨6949085955671, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (267/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118694827/97900000:ℚ),(430460037/195800000:ℚ),(22401/31250:ℚ),(461649685477/2000000000000:ℚ),(1589923483957/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0910_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002223/5000000000000:ℚ),(14499/6250000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_0_valid : cap_relativeHlawka330Band0Box0910_0.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_0) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(231827/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_1_valid : cap_relativeHlawka330Band0Box0910_1.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_1) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976576882719/10000000000000:ℚ),(1052917/50000000:ℚ),(231827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_2_valid : cap_relativeHlawka330Band0Box0910_2.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_2) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(14499/6250000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_3_valid : cap_relativeHlawka330Band0Box0910_3.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_3) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976576883927/10000000000000:ℚ),(1168121/100000000:ℚ),(1052917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_4_valid : cap_relativeHlawka330Band0Box0910_4.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_4) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(14499/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_5_valid : cap_relativeHlawka330Band0Box0910_5.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_5) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9953187271427/10000000000000:ℚ),(420883/20000000:ℚ),(420883/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_6_valid : cap_relativeHlawka330Band0Box0910_6.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_6) (p:=(267/80:ℚ)) (caps:=![⟨(605086113/625000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(605086113/625000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(605086113/625000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0910_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003431/5000000000000:ℚ),(1168909/100000000:ℚ),(1168909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0910_7_valid : cap_relativeHlawka330Band0Box0910_7.Valid (267/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0910_7) (p:=(267/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24466102317/2500000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24466102317/2500000000000:ℚ),(24466102317/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0910 : ChartReplay 128 125 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 68535125990394223666692111764482823336621492089697425593459861285055573064448175309172540878190563899119110967587709723657576257799075468932965074007479507433233810513560429541964183376102318880185205739517280725838339197082805171612050574442383248322512715164100535090019513410372023734031269962528119317118414166159092619037654887053777537025526261894437801923226957763345847385516597050075854726421373308910807866305264196969341865636744279550337949036918788368169577895736487910422359888691978206192860107700031924100376133821170285742955451713539719618857903934811402587862574980910165322621887013406998309427700635909760525311111564808407700690807774667553687384117534047727084617899827932975042135369131774081826115720813116136508487958842763206793797162550941257109131277267746239820481424798334219083132968378588470280130788205950594785401926670150460370610538707900022340153647241636500524063805097698005924508053688132339654864161523671506131983355678613675637808429905109800910835059408039420046714537916641994667677874164972026242785136801466183293076684037634352567958576449201069155447566297432840528802647403488832322491216848641835893114214384388511182121444363890754377303456027737022855167784295614181174988691048516764831084091113968258453659970962064406526083205197494669584594822285138884701280144984520915335336393412320471692882444872630649703120392667319325212413396016262633008367091801265742773119618430755398581550568743725634285065414585790002808166919680513226247792089556224601312423356071035609209465622143564585646488681968586570550132418349239324679145990398598201366783172327054009231789119770392529084416373031197503949604151517031824715434896437868283392597282661398181995225386312826499578933615186957664437552845213770767109143415595722152024834377575156992721249783566543230919811469999822618096744942511970322281579576707535897573259553461853880814706899123574829253546753720860082848749928491819801622467697942437222905925259890622339641101599063583101039339095209894222485054121854516363420415573287071938438573214658258556196350521243725085659218414115654694426371350658351327268114879069695357438846738132609196952958126140101095209512359811856020144547561157745140657251963794418628316072204215407656498214998296303262928165068829994252528258561300099538924864694501176801868869541434145852865144802152893701701479013534479129604376728942113753350241431430135847796192372781362721478231200198522129681266545501910025188862083188692402891664677234073740812248279639388256395770549941832104084947143214861864920348029350790744556778829705020677881296981196472776651290126564142918414086522091391149538964189209799427599882237064519687339417986852901221666014591207999777805905422635721146487818779321978780486417145061346465620429758814846883163819983307469316615121838154924541331690085258529544585893111286052858456539879418609215658469754923555184880847926391967815084004971575286868517912355623570723085886385273596577886482343511606027293762224350072919427858310405340747375716594168589581379464243582542347201920244272363033178778811335830818621310003105502896050858739571552937612931886718652060127856306329354321072734362972505583429748543245511435742602307659365784023842053560090637 j.val
  caps := ![cap_relativeHlawka330Band0Box0910_0,cap_relativeHlawka330Band0Box0910_1,cap_relativeHlawka330Band0Box0910_2,cap_relativeHlawka330Band0Box0910_3,cap_relativeHlawka330Band0Box0910_4,cap_relativeHlawka330Band0Box0910_5,cap_relativeHlawka330Band0Box0910_6,cap_relativeHlawka330Band0Box0910_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0910_0 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710021473898632783004375721664307506462338335488171792357796104211841375122016711178913630836349271345932873154716837673682900665340516033097809082364439685229794526837848354673119884543790178888502775026962667050335786873240948441021960579932416 (-522918299934777906285879/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_1 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710015769620661304698597158505661825806517717733173435131511996546585345107037659075152870588389418923065306872616083454275358080744563567719462358534825012230083905039801120211936773605981280398160412900710215880419275230449831969788665960984705 (-209166997855113840074403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_2 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709776632743675809329334403415158194350988472658808366436428198683231259141342987133433377835564717352092882037401000380531207916382393608844518434953082713224195355892293079105313176627024976653667796440167696900675011764776549471954742359277699 (-209153514491346464924403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_3 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709776320180499268086165305922105519709004694898672317043655083461359631630362394982057123059480506837495518199308398290165059883397931745172265433767239714562514001663828131879155098197119774813739928152940216162488321107474225309589141531521153 (-1045767474768521505606429/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_4 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709707373953140062230013264292322927694185487450541211215928673662969266422292922138088122932637962963772642080185515454598371612569401384062463371013945889492382177853351211132371404116754322162505138234038534763817645377557727342065913575440513 (-522874021929710329457793/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_5 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709450108411915721200660250125206597748233697663358988967926321656237262738769949033452077176671350473624021320965537412827903558669655881303178020655096974324776227036253587749471659761553512093055183196237309242009019984790652095921880046944385 (-1045675525634540848622871/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_6 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709583077996602088397517666593413643916267324970945112369807139597720226276140007650926011841581693290433250236312608743901037951622114243542325268947030330143447724953903446442427622221115090795513831842693683851366673131655710469807502618673283 (-1045712999569087883834943/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_7 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709582791480357273042202331751796480326643814022198226767210507859292908025656731314790407281810815501243164847781852253819678807525808000358370441438157097070364008733627047129612888321768206160802515868380056197394624058477756237932969455321217 (-5228564606287658169/1223750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_8 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709330995794721883724120643803256678379564936086610400940246144123066850991429199707636925009254009888780160792886919800952712509940977484358969776488679640535370797450889129301013147809433393753132614032736487046473166162638130630740056119804035 (-522820965415512652495293/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_9 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709330683231545707812635209570018295499119658661520774156325690146476111658161285585513648926319563104325556314011998458549202712637170277489774926209943144947241895533206314732424404472841000674857161655405096708362310372973340045913299162030209 (-209128366849471345651443/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_10 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710022489728956377278590356659438321793619663001970742894119771044788275861663293784682326589819097362922599268056013656878762381820824172432078280665789498999366635047567566766723793604615802362283283078317777266554697868223275947639092324544643 (-209167376169619750019403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_11 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709914082400559619119181856774388849290950459480965852980898746526406954612951187292688635411586748960616090510911758985623436247970604442663896130093965784695860203449048559415556777825699842900612470361149399051749762692503907955566078512713859 (-209161266242936098679403/48950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_12 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709604410433401215443772313570275067927097366163911772356089167382863154784704260142018088678559856844183489588774423551787775341940609784845528359767126285874666478395383013733928545586541081485383772504456871526583770079666867192161458780106883 (-522859502754041640418929/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_13 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710334688248458643762922670543680512819907475779932102462096054456105291613929742669457302532048922034392636761805379582572607970334628194244777989978541588120603824513903294289741222888762625538725499414104389786238748971886860525992111005458694 (-522962441872898159282793/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_14 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710231594494062950178520373111054507912950083419406818964329304294668027095209722020582324841895928580146359656761144533047041453920760268786460044887829946245678995760838737536291322429282991881018141278123913055954453154343841657538480123896070 (-32684244242102860175121/7648437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_15 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710497325287986026304334824114354140670249076681551254491655879978796592776652183911172957435290250079171387278731053923033844786681709795775436045234458794495055298381643671553919132327476356314673803860414365459924355002466481988407252919476486 (-2042911545076118828769/478027343750000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_16 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709638948664409468087113433074623127276966053399149306094119625754030141044662579947554388213666259033260370916356864392575572731805939323082136424534794077357248938358752025564234848296638058859245120332412062842341664923829158059748389709488259 (-1045728734080051454684943/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_17 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3709525123574285622325934078262023437702150559210148231921873256383768472090776380769502513887740086954950465455019433579271374266358236326512913282006836041618017799948365327909146429483290263342644373513215545781746930615516724276558269673660547 (-522848329798166668200393/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_18 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710583202020740732884112845295499627051005489947763904777114064799488641206345300020837029389524501908422349924049906804959709403393122691854243579665838407957632396633955841208865026293962482017656603753251795336754123620961279869228647976231174 (-522997470364210665182793/122375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_19 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3710484171587639864729111493112114320743606060881250394148326017088981825802102435849328851797436059055466617015152118910823578738626108048090929256409326993590096699571964767491993153505428469311945909050212007601717273857005154407914488663859462 (-1045967021566542558632643/244750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0910_20 : ReplayLeaf 125 8 := (decodeReplayLeaf 16 3707514352565732912693446624965738863948394285208224691541751073109071590170475617510954038688835567676860695814093369365337597283586456999369762352812146606722790729061240403293142599030042574595460995026588853221766256436410157372165872824836359 (-1045129845251940917510799/244750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0910 : ChartTree 125 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0910_0)
              (.leaf leaf_relativeHlawka330Band0Box0910_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0910_2)
              (.leaf leaf_relativeHlawka330Band0Box0910_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0910_4)
            (.leaf leaf_relativeHlawka330Band0Box0910_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0910_6)
            (.leaf leaf_relativeHlawka330Band0Box0910_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0910_8)
            (.leaf leaf_relativeHlawka330Band0Box0910_9))))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0910_10)
              (.leaf leaf_relativeHlawka330Band0Box0910_11))
            (.leaf leaf_relativeHlawka330Band0Box0910_12))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0910_13)
              (.leaf leaf_relativeHlawka330Band0Box0910_14))
            (.leaf leaf_relativeHlawka330Band0Box0910_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0910_16)
            (.leaf leaf_relativeHlawka330Band0Box0910_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0910_18)
            (.leaf leaf_relativeHlawka330Band0Box0910_19)))))
    (.leaf leaf_relativeHlawka330Band0Box0910_20)

private def supportIndex_relativeHlawka330Band0Box0910 {n : ℕ} (start : ℕ) (h : start+n≤125)
    (j : Fin n) : Fin 125 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0910_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0910.support (supportIndex_relativeHlawka330Band0Box0910 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0910_through125 : ∀ j : Fin 61, ((model_relativeHlawka330Band0Box0910.support (supportIndex_relativeHlawka330Band0Box0910 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0910 : ∀ j, ((model_relativeHlawka330Band0Box0910.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0910 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0910_through64 a
    rwa [hEq] at hValid
  by_cases ht125 : j.val<125
  · let a : Fin 61 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0910 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0910_through125 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0910_0_valid : leaf_relativeHlawka330Band0Box0910_0.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0910_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_1_valid : leaf_relativeHlawka330Band0Box0910_1.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0910_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_2_valid : leaf_relativeHlawka330Band0Box0910_2.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0910_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_3_valid : leaf_relativeHlawka330Band0Box0910_3.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0910_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_4_valid : leaf_relativeHlawka330Band0Box0910_4.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0910_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_5_valid : leaf_relativeHlawka330Band0Box0910_5.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0910_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_6_valid : leaf_relativeHlawka330Band0Box0910_6.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0910_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_7_valid : leaf_relativeHlawka330Band0Box0910_7.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0910_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_8_valid : leaf_relativeHlawka330Band0Box0910_8.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0910_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_9_valid : leaf_relativeHlawka330Band0Box0910_9.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0910_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_10_valid : leaf_relativeHlawka330Band0Box0910_10.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0910_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_11_valid : leaf_relativeHlawka330Band0Box0910_11.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0910_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_12_valid : leaf_relativeHlawka330Band0Box0910_12.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0910_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_13_valid : leaf_relativeHlawka330Band0Box0910_13.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0910_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_14_valid : leaf_relativeHlawka330Band0Box0910_14.Valid model_relativeHlawka330Band0Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0910_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_15_valid : leaf_relativeHlawka330Band0Box0910_15.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0910_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_16_valid : leaf_relativeHlawka330Band0Box0910_16.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0910_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_17_valid : leaf_relativeHlawka330Band0Box0910_17.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0910_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_18_valid : leaf_relativeHlawka330Band0Box0910_18.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0910_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_19_valid : leaf_relativeHlawka330Band0Box0910_19.Valid model_relativeHlawka330Band0Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0910_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0910_20_valid : leaf_relativeHlawka330Band0Box0910_20.Valid model_relativeHlawka330Band0Box0910 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0910) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0910_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0910 : tree_relativeHlawka330Band0Box0910.Valid model_relativeHlawka330Band0Box0910 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0910_0_valid,leaf_relativeHlawka330Band0Box0910_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0910_2_valid,leaf_relativeHlawka330Band0Box0910_3_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0910_4_valid,leaf_relativeHlawka330Band0Box0910_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0910_6_valid,leaf_relativeHlawka330Band0Box0910_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0910_8_valid,leaf_relativeHlawka330Band0Box0910_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0910_10_valid,leaf_relativeHlawka330Band0Box0910_11_valid⟩,leaf_relativeHlawka330Band0Box0910_12_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0910_13_valid,leaf_relativeHlawka330Band0Box0910_14_valid⟩,leaf_relativeHlawka330Band0Box0910_15_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0910_16_valid,leaf_relativeHlawka330Band0Box0910_17_valid⟩,⟨leaf_relativeHlawka330Band0Box0910_18_valid,leaf_relativeHlawka330Band0Box0910_19_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0910_20_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0910 (p : ℝ) (hpa : (267/80 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0910.orders model_relativeHlawka330Band0Box0910.signs := by
    simpa only [model_relativeHlawka330Band0Box0910,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0910.orders model_relativeHlawka330Band0Box0910.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0910.orders model_relativeHlawka330Band0Box0910.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0910.caps j).Valid (267/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0910_0_valid
    · exact cap_relativeHlawka330Band0Box0910_1_valid
    · exact cap_relativeHlawka330Band0Box0910_2_valid
    · exact cap_relativeHlawka330Band0Box0910_3_valid
    · exact cap_relativeHlawka330Band0Box0910_4_valid
    · exact cap_relativeHlawka330Band0Box0910_5_valid
    · exact cap_relativeHlawka330Band0Box0910_6_valid
    · exact cap_relativeHlawka330Band0Box0910_7_valid
  have hExtra : model_relativeHlawka330Band0Box0910.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0910.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0910,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0910.signs i (model_relativeHlawka330Band0Box0910.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0910 p (267/80 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box0910,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0910 valid_relativeHlawka330Band0Box0910
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (267/80 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118694827/97900000 : ℝ) (430460037/195800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0910 p ha hb X h he ht

#print axioms solution
