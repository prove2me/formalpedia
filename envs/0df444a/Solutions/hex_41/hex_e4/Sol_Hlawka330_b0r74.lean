-- Prove2me | solution 1 for Hlawka330.b0r74
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:51:40.038373+00:00
-- url     : https://prove2.me/submissions/8435e47b-8aa1-43c1-b37c-e4cd345977ee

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

def gridExponentsRelative267d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111733592500, 10111733592503), (10223838349296, 10223838349299), (10336312633989, 10336312633992),
  (10449154829856, 10449154829859), (10562363339461, 10562363339464), (10675936584281, 10675936584284), (10789873004345, 10789873004348),
  (10904171057878, 10904171057881), (11018829220958, 11018829220961), (11133845987178, 11133845987181), (11249219867320, 11249219867323),
  (11364949389037, 11364949389040), (11481033096542, 11481033096545), (11597469550306, 11597469550309), (11714257326763, 11714257326766),
  (11831395018019, 11831395018022), (11948881231580, 11948881231583), (12066714590068, 12066714590071), (12184893730961, 12184893730964),
  (12303417306333, 12303417306336), (12422283982596, 12422283982599), (12541492440254, 12541492440257), (12661041373662, 12661041373665),
  (12780929490788, 12780929490791), (12901155512983, 12901155512986), (13021718174758, 13021718174761), (13142616223558, 13142616223561),
  (13263848419553, 13263848419556), (13385413535426, 13385413535429), (13507310356167, 13507310356170), (13629537678872, 13629537678875),
  (13752094312547, 13752094312550), (13874979077918, 13874979077921), (13998190807244, 13998190807247), (14121728344128, 14121728344131),
  (14245590543344, 14245590543347), (14369776270661, 14369776270664), (14494284402666, 14494284402669), (14619113826603, 14619113826606),
  (14744263440204, 14744263440207), (14869732151529, 14869732151532), (14995518878811, 14995518878814), (15121622550299, 15121622550302),
  (15248042104108, 15248042104111), (15374776488074, 15374776488077), (15501824659604, 15501824659607), (15629185585538, 15629185585541),
  (15756858242010, 15756858242013), (15884841614311, 15884841614314), (16013134696757, 16013134696760), (16141736492556, 16141736492559),
  (16270646013682, 16270646013685), (16399862280751, 16399862280754), (16529384322894, 16529384322897), (16659211177641, 16659211177644),
  (16789341890797, 16789341890800), (16919775516334, 16919775516337), (17050511116271, 17050511116274), (17181547760564, 17181547760567),
  (17312884526999, 17312884527002), (17444520501082, 17444520501085), (17576454775935, 17576454775938), (17708686452193, 17708686452196),
  (17841214637903, 17841214637906), (17974038448424, 17974038448427), (18107157006327, 18107157006330), (18240569441304, 18240569441307),
  (18374274890073, 18374274890076), (18508272496280, 18508272496283), (18642561410418, 18642561410421), (18777140789728, 18777140789731),
  (18912009798121, 18912009798124), (19047167606083, 19047167606086), (19182613390598, 19182613390601), (19318346335063, 19318346335066),
  (19454365629205, 19454365629208), (19590670469002, 19590670469005), (19727260056606, 19727260056609), (19864133600263, 19864133600266),
  (20001290314240, 20001290314243), (20138729418749, 20138729418752), (20276450139874, 20276450139877), (20414451709499, 20414451709502),
  (20552733365236, 20552733365239), (20691294350359, 20691294350362), (20830133913731, 20830133913734), (20969251309741, 20969251309744),
  (21108645798234, 21108645798237), (21248316644448, 21248316644451), (21388263118950, 21388263118953), (21528484497575, 21528484497578),
  (21668980061358, 21668980061361), (21809749096479, 21809749096482), (21950790894202, 21950790894205), (22092104750814, 22092104750817),
  (22233689967567, 22233689967570), (22375545850625, 22375545850628), (22517671711002, 22517671711005), (22660066864511, 22660066864514),
  (22802730631709, 22802730631712), (22945662337840, 22945662337843), (23088861312786, 23088861312789), (23232326891017, 23232326891020),
  (23376058411532, 23376058411535), (23520055217817, 23520055217820), (23664316657790, 23664316657793), (23808842083755, 23808842083758),
  (23953630852354, 23953630852357), (24098682324519, 24098682324522), (24243995865422, 24243995865425), (24389570844437, 24389570844440),
  (24535406635087, 24535406635090), (24681502615004, 24681502615007), (24827858165882, 24827858165885), (24974472673439, 24974472673442),
  (25121345527368, 25121345527371), (25268476121297, 25268476121300), (25415863852753, 25415863852756), (25563508123112, 25563508123115),
  (25711408337566, 25711408337569), (25859563905082, 25859563905085), (26007974238360, 26007974238363), (26156638753797, 26156638753800),
  (26305556871450, 26305556871453), (26454728014996, 26454728014999), (26604151611697, 26604151611700), (26753827092363, 26753827092366),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative267d80n128[i.val]!⟩

theorem supportGridValidRelative267d80n128 : supportGridRelative267d80n128.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (533/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (462609059249/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1593712553373/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2462609059249/2000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2462609059249/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(533/160:ℚ)) ⟨2462609059249, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6953378924809/5000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6953378924809/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(533/160:ℚ)) ⟨6953378924809, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (533/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(54580763/45100000:ℚ),(2582966289/1172600000:ℚ),(22401/31250:ℚ),(462609059249/2000000000000:ℚ),(1593712553373/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0740_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_0_valid : cap_relativeHlawka330Band0Box0740_0.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_0) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_1_valid : cap_relativeHlawka330Band0Box0740_1.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_1) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(265883/12500000:ℚ),(117649/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_2_valid : cap_relativeHlawka330Band0Box0740_2.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_2) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(265883/12500000:ℚ),(236091/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_3_valid : cap_relativeHlawka330Band0Box0740_3.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_3) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_4_valid : cap_relativeHlawka330Band0Box0740_4.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_4) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_5_valid : cap_relativeHlawka330Band0Box0740_5.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_5) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(236091/20000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_6_valid : cap_relativeHlawka330Band0Box0740_6.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_6) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9986129300609/10000000000000:ℚ),(269023/20000000:ℚ),(117649/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_7_valid : cap_relativeHlawka330Band0Box0740_7.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_7) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(37860425241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37860425241/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9956806218467/10000000000000:ℚ),(2909013/100000000:ℚ),(234837/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_8_valid : cap_relativeHlawka330Band0Box0740_8.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_8) (p:=(533/160:ℚ)) (caps:=![⟨(37860425241/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37860425241/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(117649/50000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_9_valid : cap_relativeHlawka330Band0Box0740_9.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_9) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0740_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9952744135111/10000000000000:ℚ),(2125613/100000000:ℚ),(2125613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0740_10_valid : cap_relativeHlawka330Band0Box0740_10.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0740_10) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0740 : ChartReplay 128 127 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 188495556368557220742500684412203753175154665543613502905995208554401175658472815808129171923059742705829452057499484563218338332444549470324052802012467324442069378938206334786209327057413807705492980937515615650652382611357954336549596646306989331809807088925774972078251276941320722073051741792530426948487989017064382271788168702858178439524409255069491367124945672200960283969380951155093740082980128958922248650094784993186823671622679484082531464158687240680717787386219464255681052027612426940710671771505699081692468028244762284676305353815713657928569437344604658873814388734905925029788583525761392854789998499096761494745500021464876282057118785816717229760807407385384601493211447999259090180278970791001748678925437057292673255146104572827721195498228002526646776669361984415549773656817424895603620493060166810055998284164578247417514209431796421442442109963681010506311897556347550628474632845109312040883103581346134073483070712596032943776540195643574557435582237891292467680593971539502709702976182948715756709918408569431697974212512214179715567036908245373229088483876116463494073808899259957246598573923589266142344065032735395359110965683477365829264078962974770701285368268750649753873763801933395065666390906909726003795790858138536120476297078011136612403880112978294920348438104970020455027184456991652997645032455437461996671683483362067329223546679700374401108482364114143880110122830786603984969797525462553474635166680351668913138369745162336018766820928126031557885160835802481498364064596066500737286440972892058501892764548073440510431590089193032276373312801889044672960351188012330507599851397903523387583798190714918440658779400565605770718448555001488287967096084688614062176602902415410008391930144962919320969720112141043496242880503392107840675373327799624748208918464025319862098164698228321742539041518112257710561625994835348528842116113133949958887283942516673963411724765708202219291105657933239977687142583500620226669755506373810605065238431057527741494374304581077812414455358246223694640825959277609092483074798274925706824710267617646032205276886131012799312558413642673702882903939890683707035059242618715978598206347095909902170867363021209745929959806906780770542093774156846712931872337657325218266612170096476017951352359402810915501484770898757739851051990555673242563751010580914716290249037578056745701218048392760360386865452815772993475575888635865963809947467668429806817631043748508236512923312050798532094747924801897063387169976988681995227403092771380514566212719492638317602503698549074403709341023218268526298230261449342169355931825549710327748468575128008220818377210456681632728040401889176070606495976494788347735532228350687663197553530390529711135091193305256447626070048800183663905855571086237811036512202278149036339456296543741486043212671266621490309523254263053348981999874028024620546414140578198494141745666536227502114092729327446864800703687781102954962048662058584806304634580233062698067453041849783533242695102280423395244978139911579247629991449166028164911447833354364456891202915102701986641398435942863673565418292206111801049872921437262740329499852253831059370680175950493386045752322871340390935435246851035363194382148872683078159356282936488824641452281867763330747047820876057117004423915168 j.val
  caps := ![cap_relativeHlawka330Band0Box0740_0,cap_relativeHlawka330Band0Box0740_1,cap_relativeHlawka330Band0Box0740_2,cap_relativeHlawka330Band0Box0740_3,cap_relativeHlawka330Band0Box0740_4,cap_relativeHlawka330Band0Box0740_5,cap_relativeHlawka330Band0Box0740_6,cap_relativeHlawka330Band0Box0740_7,cap_relativeHlawka330Band0Box0740_8,cap_relativeHlawka330Band0Box0740_9,cap_relativeHlawka330Band0Box0740_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0740_0 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3698588381745518926603494275437104391520582271779747279146784758330821473062993507316863662112060371994737452966790483978908626090886608334834385100945937680815882678684406710238929428921767996821689190859347488009467662202017786646189623506432256 (-960610332002742273784827/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_1 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3698267014706172303765634760477003298609785597185260309131162050045330513109098199515147358947821806556104195571829314713681177296403410066607142693358178845718513088563185743879583962599193447378802682793138303100933038958524013665704202923208960 (-15008232441897003225579/3523437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_2 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3689806163939583032278352530720706186975159826699287248654148918428922002711252254329154743789961136634092502569070553008076462354660966880055843865005468927095773097216795114216831689598513817991252145565541822311679576981233552119645140020895872 (-239582344936060242594427/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_3 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3697817210248197589198456732403112240136398175208671065794817283800828171969259345564430583115708907156837844810808607855273706148523124871878071273529636174574861804905401221201382349414093909676475373992890778666762262923342770619090738411794693 (-960410039737647008239317/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_4 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699622601202831088574425343546489743001300227073414371450006905701154696860046357919860085462196068605023208149385251031066863750050063924719136394831022412601398738452157228263380362415371933125177892965053803791971479816793363075434505260822785 (-96087894247077813223149/22550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_5 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3697621154995712049112521151214519713696216252978139183335341555889606140558688779978845134907045444559271594601528898340292281486659088631087140972783265684061471827856697889634379351696122966574812109518042770954828798569397316379965678599074049 (-960359119125576115506621/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_6 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3694524226948678690514120686623748078320972452771503613377501123700467522100191435391620419665782813548632545528453296837632941173439334280906873105723940044402312672677816605526362432359282986394187426329166871378266504724370168473930856957268098 (-959554775707390248025447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_7 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699760337375960311480657474984992025300458720134553892489713154116231145659187150092296970129904968992115790971545258261149460702544042655171099923645288182354394041014014428083103282903516297747817427764719918913866546463198366710753918897156353 (-960914715965756368501371/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_8 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3698145766240605258323191145247729778205682809575967124755883788775586181200822523755419731176039069979879067874396308366762270646680000840832599020072400195166729019584903866056944120456491801533748587957527156184727031590092317777494548799090945 (-960495372833527910464893/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_9 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3698529046835838717655140276364332554342044653547979689822977397287716704513713673234242845560811982560281686221794518716065864644750766024256988990753981707090885130817921959336611890114716865594849730100529036501802639222137042491256085572022529 (-960594919917092087347241/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_10 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3695218586045364882905181556431754687481052573547255107425965181274480786189644047484688114626222110729808753244391228810363802770854193787533812081989636290168208314320252927757236932309981368225382337507026558083168823293640709034184029426724994 (-479867557796278616570757/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_11 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699222598477652278940430911942083788251715876749957889351809096914331488750560926421638668858821901179830274776998895512068546750339328212419825081325328590258919192012846560581278997990322539494994698445558898902131597227300256659859746904142080 (-960775064732733329726817/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_12 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699432041852866562234581711967621405628255202665599195713496109960394714637823573628572924329884676546323862132038897027425375394505339711440427305788140593049974928683925973148412579940863982012138504173641737659011848729924004726603078894940416 (-480414717750387457739523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_13 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699284095282636975525518186896063164665946441813555051236860842450563666048191147621981759653778366086179370712857326658773705915343895255923272752169159077223244553675179792777138023497320436099504700609065303064715077044042693625085431751745664 (-480395514694723888420773/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_14 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3697919626782377919964957648753241446879539159239316951202094683019382867978461933206283273606233862988900482635055128706810733743701140015791529864122271204121568395524362326178441949760677236916796080096717684273505452858212551416142641539907712 (-960436656925680733331307/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_15 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3698710411619027098730711849902891375519129224254376136625397698683304804637683128065031526565138688924625672630909854458278084725040347017462811529088035283472111010533575554434741152046010176047867871694448738563529457948591423867480513297838340 (-192128405594601195817857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_16 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699150188008420899829351639272339666171769240386223861227315084157275376748235048089643958611258266067336165991781960294859984270090676528623400629085157901701571816971948238328194700271628638011024939764070994469894058384479120468532990864847108 (-480378116948353384814523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_17 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699707175589017482328672158864480190154185520944122720160888573499776945592077987492611700715400920211111811423404099837300601516716542492792073455399191594700059033864158104858790748717864365340719961096439762660344411147322862104245495611060484 (-960900900788521018331307/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0740_18 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3699629607827372120299201631188201501029250270663341028149919546305103528396815656895756868624330175706611252387776953804138372986489800228799198938184493758953685088993928267734190283404200642228976972564648259524648791541506932300280917787066498 (-480440376154574398841099/112750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0740 : ChartTree 127 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0740_0)
          (.leaf leaf_relativeHlawka330Band0Box0740_1))
        (.leaf leaf_relativeHlawka330Band0Box0740_2))
      (.leaf leaf_relativeHlawka330Band0Box0740_3))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0740_4)
                (.leaf leaf_relativeHlawka330Band0Box0740_5))
              (.leaf leaf_relativeHlawka330Band0Box0740_6))
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0740_7)
                  (.leaf leaf_relativeHlawka330Band0Box0740_8))
                (.leaf leaf_relativeHlawka330Band0Box0740_9))
              (.leaf leaf_relativeHlawka330Band0Box0740_10)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0740_11)
            (.leaf leaf_relativeHlawka330Band0Box0740_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0740_13)
          (.leaf leaf_relativeHlawka330Band0Box0740_14)))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0740_15)
            (.leaf leaf_relativeHlawka330Band0Box0740_16))
          (.leaf leaf_relativeHlawka330Band0Box0740_17))
        (.leaf leaf_relativeHlawka330Band0Box0740_18)))

private def supportIndex_relativeHlawka330Band0Box0740 {n : ℕ} (start : ℕ) (h : start+n≤127)
    (j : Fin n) : Fin 127 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0740_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0740.support (supportIndex_relativeHlawka330Band0Box0740 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0740_through127 : ∀ j : Fin 63, ((model_relativeHlawka330Band0Box0740.support (supportIndex_relativeHlawka330Band0Box0740 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0740 : ∀ j, ((model_relativeHlawka330Band0Box0740.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0740 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0740_through64 a
    rwa [hEq] at hValid
  by_cases ht127 : j.val<127
  · let a : Fin 63 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0740 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0740_through127 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0740_0_valid : leaf_relativeHlawka330Band0Box0740_0.Valid model_relativeHlawka330Band0Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0740_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_1_valid : leaf_relativeHlawka330Band0Box0740_1.Valid model_relativeHlawka330Band0Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0740_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_2_valid : leaf_relativeHlawka330Band0Box0740_2.Valid model_relativeHlawka330Band0Box0740 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0740_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_3_valid : leaf_relativeHlawka330Band0Box0740_3.Valid model_relativeHlawka330Band0Box0740 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0740_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_4_valid : leaf_relativeHlawka330Band0Box0740_4.Valid model_relativeHlawka330Band0Box0740 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0740_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_5_valid : leaf_relativeHlawka330Band0Box0740_5.Valid model_relativeHlawka330Band0Box0740 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0740_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_6_valid : leaf_relativeHlawka330Band0Box0740_6.Valid model_relativeHlawka330Band0Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0740_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_7_valid : leaf_relativeHlawka330Band0Box0740_7.Valid model_relativeHlawka330Band0Box0740 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0740_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_8_valid : leaf_relativeHlawka330Band0Box0740_8.Valid model_relativeHlawka330Band0Box0740 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0740_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_9_valid : leaf_relativeHlawka330Band0Box0740_9.Valid model_relativeHlawka330Band0Box0740 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0740_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_10_valid : leaf_relativeHlawka330Band0Box0740_10.Valid model_relativeHlawka330Band0Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0740_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_11_valid : leaf_relativeHlawka330Band0Box0740_11.Valid model_relativeHlawka330Band0Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0740_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_12_valid : leaf_relativeHlawka330Band0Box0740_12.Valid model_relativeHlawka330Band0Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0740_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_13_valid : leaf_relativeHlawka330Band0Box0740_13.Valid model_relativeHlawka330Band0Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0740_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_14_valid : leaf_relativeHlawka330Band0Box0740_14.Valid model_relativeHlawka330Band0Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0740_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_15_valid : leaf_relativeHlawka330Band0Box0740_15.Valid model_relativeHlawka330Band0Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0740_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_16_valid : leaf_relativeHlawka330Band0Box0740_16.Valid model_relativeHlawka330Band0Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0740_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_17_valid : leaf_relativeHlawka330Band0Box0740_17.Valid model_relativeHlawka330Band0Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0740_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0740_18_valid : leaf_relativeHlawka330Band0Box0740_18.Valid model_relativeHlawka330Band0Box0740 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0740) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0740_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0740 : tree_relativeHlawka330Band0Box0740.Valid model_relativeHlawka330Band0Box0740 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0740_0_valid,leaf_relativeHlawka330Band0Box0740_1_valid⟩,leaf_relativeHlawka330Band0Box0740_2_valid⟩,leaf_relativeHlawka330Band0Box0740_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0740_4_valid,leaf_relativeHlawka330Band0Box0740_5_valid⟩,leaf_relativeHlawka330Band0Box0740_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0740_7_valid,leaf_relativeHlawka330Band0Box0740_8_valid⟩,leaf_relativeHlawka330Band0Box0740_9_valid⟩,leaf_relativeHlawka330Band0Box0740_10_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0740_11_valid,leaf_relativeHlawka330Band0Box0740_12_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0740_13_valid,leaf_relativeHlawka330Band0Box0740_14_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0740_15_valid,leaf_relativeHlawka330Band0Box0740_16_valid⟩,leaf_relativeHlawka330Band0Box0740_17_valid⟩,leaf_relativeHlawka330Band0Box0740_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0740 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0740.orders model_relativeHlawka330Band0Box0740.signs := by
    simpa only [model_relativeHlawka330Band0Box0740,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0740.orders model_relativeHlawka330Band0Box0740.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0740.orders model_relativeHlawka330Band0Box0740.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0740.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0740_0_valid
    · exact cap_relativeHlawka330Band0Box0740_1_valid
    · exact cap_relativeHlawka330Band0Box0740_2_valid
    · exact cap_relativeHlawka330Band0Box0740_3_valid
    · exact cap_relativeHlawka330Band0Box0740_4_valid
    · exact cap_relativeHlawka330Band0Box0740_5_valid
    · exact cap_relativeHlawka330Band0Box0740_6_valid
    · exact cap_relativeHlawka330Band0Box0740_7_valid
    · exact cap_relativeHlawka330Band0Box0740_8_valid
    · exact cap_relativeHlawka330Band0Box0740_9_valid
    · exact cap_relativeHlawka330Band0Box0740_10_valid
  have hExtra : model_relativeHlawka330Band0Box0740.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0740.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0740,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0740.signs i (model_relativeHlawka330Band0Box0740.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0740 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0740,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0740 valid_relativeHlawka330Band0Box0740
private def model_relativeHlawka330Band0Box0741 : ChartReplay 128 107 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 3344039342075216778941222328389753153700646360513141820384246355001178300931483037312119837499420528787933425448970684611772729490248819218561398995812856662754896893123617386974455849382387618425249864355342658825184394812923080280151157414864720224180870286704987950717176336681787388125769276792331047286465172556082055927097775890656976016232804528532261539728525902406365938714695051098345921707709370217231306958753594947263284858174267848075343188545224612405883650329270031527658557924668906740581079008577408430403591930258634134832322265166691401123435085498971668274025126228682574828277615001920233621571762853905746327725828288328772241711715979118170345680430311454815266567996835223531145968404932729641949894926617979588739853121963656817291225086185900156063278738521464829748798965650021915015672579882397072622094647316122283677500774732687628344716384742094377234499279573819248084893234554614125423176504955996026853258340210938764976001703627207152974123188936834225197161677117166882850227978237797787932768707559488801284364405473921159437445353943745604377550499095817560897927621883490862163134256282166863969588947330742868026097600969855048477688696991947314695349085173771940887686415457487904812478196295759283581696080444571551336658162195215255491026382667444262638833303237144565591809721289807659443778987150880061170883339530742216333946172853838475324928561233299632978258276709088169407016853646606342191810555526611516551279956527981925399586937561417572699539964241890413980818691743338438514295988367859642605072647563772338822312433416720805740125612380891004787480671681790583711761544349800086188847625936348954115535454960681171337342596961542852014482804525662315081722994645546093262640529541920116226685918978607643808361165284793056410458730252813301996764714077465990234457322532054823266379597240379022012443771522997283338870273875147232744912963788423860452385834588342433836355317175684247504447431826070371689280814321294299526915300794140294174424636988344175456754865114592871390908809213547715453289102261329215512412518792308919875794738070568341654814494262447260244010472496234842030259692478465901254021359548031253204271342697009534924138324340641479761387974641095975852568151962282804917618915345825780719774871117323253429363826323051565838567694646010342479670676375347905718983665214797242409726764896590239373866666752750993231274367691654736885569550203706559699628460603144969631142703598069739910827580574001595434952417799953306347904480514216540843854719509299018785669266618893939249363870908464318132877983282575720393816569110898299810445947958779147266305861951803376744538585726818250575819657359027904192560932414922066676436686114334392833372818822651542252360968461667730933139374855853848 j.val
  caps := ![cap_relativeHlawka330Band0Box0740_0,cap_relativeHlawka330Band0Box0740_1,cap_relativeHlawka330Band0Box0740_2,cap_relativeHlawka330Band0Box0740_4,cap_relativeHlawka330Band0Box0740_10,cap_relativeHlawka330Band0Box0740_6,cap_relativeHlawka330Band0Box0740_3,cap_relativeHlawka330Band0Box0740_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0741_0 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699621585372507516179629121409279760755610493168329182296268706038911156093951130994616199567615228585540953900214994469983134444012116572907679550614715678500714473595977415582028106392643190511519091971524266017141477284672627859623663989088385 (-960878710893759698884827/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_1 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699610150769632166889806908338920059202372593011522250047109987985676076591337606320533818541083942694944967341495790610845129295667011971575758167254753602290741501240544477039339907794729174137597925673813260446983654305888495881934665132126337 (-30027366409136547010533/7046875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_2 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699684957556551654536775852772122145718642180734522569836764633861642786059320153271503768915786979481949705588986020473578785523357910471957837974282114550775252092362992957033023239559487626163088339852593242714848115213578829203076432802685057 (-7506993193616647786227/1761718750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_3 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699714781292979270296771502407086273462466457095363704715702488566374102535424439761244591113416078193271959100402867341023061816602619168866772172216747561177394130558325004666411039062767425160537770698816549769994358918064590625240915740442753 (-192180577061273144617857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_4 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699523284253485004763225308255193306275613414329808084623839083418460564598480743269327060839750402519963123112199615389682631123418658445167107307252436434863537145231596237768637135877873920956663069741961802825524278020897093197032911591309443 (-7506665224100396348727/1761718750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_5 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699609707971798639833720509507483555055586558193680608472700290202981931880086230241124690584450096484725227823821003152493463765871178662325547525291065503100448567973697559918873109652843002306234799740779462719378312643052170844048990534008963 (-192175120059050427187857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_6 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3698005295139681564085676799475720355954615762504484764764721024803484350517044501906057546460333363505889607148605773520857725334019365404367232210684185475867227513220050082513223717888394573600391277978806919672184417636587310203735730866155780 (-960458886130394735126817/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_7 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3698122297955433399308511717770923037102415459424066831146070711618992192782063086331774973027419807102691042216530843258574110630311433530426690410945225699028814280871084541098195260313921064403013492055402068931240259956940262193156476275323140 (-480244635518171385464523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_8 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3698205700229706790910196254011499297737165256885252566983290760912592243641292091383987516583572990323656224071130591592694941905626748416580640022335955556883630301388478726194832999613695865230067455571590615993560415204028185045544231389425924 (-480255470541862177589523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_9 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3698396285626603294954766964334349806845600570157244366433964748614456103383911529847352183657635236101197405423664719207070155536718783509490265964171306037474763587340362920659653741217230925075222354026128072380959487692994110307395846433206532 (-960560437864895632867437/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_10 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699235048910851439492479813079380904149969161949898349357031577492697622943317313055290947375508863643020444731622431200353665556523546398718774050975506118427431006621292632383806343814018826108322242127203954375903315845379626357327424962871425 (-480389143198007063511609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_11 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3699790395534770893424762646907415357889881881445499821385082963108823342572249232426053350485317492521614676395242695400220185461079323522525485573844175875358506813959201949306952152211355446050236549361221774056275995223633848326361068935639302 (-960922526077592396493807/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0741_12 : ReplayLeaf 107 8 := (decodeReplayLeaf 16 3697375584526676715471910437219202097578450709181079755316387945141421166671467710392310974939648821541400293303526212515983847481105641781252866069970274209243424717989094233721848619813358227418507583137263104644475922788481022558673539731091719 (-960295349825791814839317/225500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0741 : ChartTree 107 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0741_0)
            (.leaf leaf_relativeHlawka330Band0Box0741_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0741_2)
            (.leaf leaf_relativeHlawka330Band0Box0741_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0741_4)
            (.leaf leaf_relativeHlawka330Band0Box0741_5))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0741_6)
              (.leaf leaf_relativeHlawka330Band0Box0741_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0741_8)
              (.leaf leaf_relativeHlawka330Band0Box0741_9)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0741_10)
        (.leaf leaf_relativeHlawka330Band0Box0741_11)))
    (.leaf leaf_relativeHlawka330Band0Box0741_12)

private def supportIndex_relativeHlawka330Band0Box0741 {n : ℕ} (start : ℕ) (h : start+n≤107)
    (j : Fin n) : Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0741_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0741.support (supportIndex_relativeHlawka330Band0Box0741 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0741_through107 : ∀ j : Fin 43, ((model_relativeHlawka330Band0Box0741.support (supportIndex_relativeHlawka330Band0Box0741 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0741 : ∀ j, ((model_relativeHlawka330Band0Box0741.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0741 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0741_through64 a
    rwa [hEq] at hValid
  by_cases ht107 : j.val<107
  · let a : Fin 43 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0741 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0741_through107 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0741_0_valid : leaf_relativeHlawka330Band0Box0741_0.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0741_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_1_valid : leaf_relativeHlawka330Band0Box0741_1.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0741_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_2_valid : leaf_relativeHlawka330Band0Box0741_2.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0741_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_3_valid : leaf_relativeHlawka330Band0Box0741_3.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0741_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_4_valid : leaf_relativeHlawka330Band0Box0741_4.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0741_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_5_valid : leaf_relativeHlawka330Band0Box0741_5.Valid model_relativeHlawka330Band0Box0741 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0741_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_6_valid : leaf_relativeHlawka330Band0Box0741_6.Valid model_relativeHlawka330Band0Box0741 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0741_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_7_valid : leaf_relativeHlawka330Band0Box0741_7.Valid model_relativeHlawka330Band0Box0741 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0741_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_8_valid : leaf_relativeHlawka330Band0Box0741_8.Valid model_relativeHlawka330Band0Box0741 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0741_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_9_valid : leaf_relativeHlawka330Band0Box0741_9.Valid model_relativeHlawka330Band0Box0741 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0741_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_10_valid : leaf_relativeHlawka330Band0Box0741_10.Valid model_relativeHlawka330Band0Box0741 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0741_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_11_valid : leaf_relativeHlawka330Band0Box0741_11.Valid model_relativeHlawka330Band0Box0741 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0741_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0741_12_valid : leaf_relativeHlawka330Band0Box0741_12.Valid model_relativeHlawka330Band0Box0741 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0741) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0741_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0741 : tree_relativeHlawka330Band0Box0741.Valid model_relativeHlawka330Band0Box0741 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0741_0_valid,leaf_relativeHlawka330Band0Box0741_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0741_2_valid,leaf_relativeHlawka330Band0Box0741_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0741_4_valid,leaf_relativeHlawka330Band0Box0741_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0741_6_valid,leaf_relativeHlawka330Band0Box0741_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0741_8_valid,leaf_relativeHlawka330Band0Box0741_9_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0741_10_valid,leaf_relativeHlawka330Band0Box0741_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0741_12_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0741 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0741.orders model_relativeHlawka330Band0Box0741.signs := by
    simpa only [model_relativeHlawka330Band0Box0741,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0741.orders model_relativeHlawka330Band0Box0741.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0741.orders model_relativeHlawka330Band0Box0741.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0741.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0740_0_valid
    · exact cap_relativeHlawka330Band0Box0740_1_valid
    · exact cap_relativeHlawka330Band0Box0740_2_valid
    · exact cap_relativeHlawka330Band0Box0740_4_valid
    · exact cap_relativeHlawka330Band0Box0740_10_valid
    · exact cap_relativeHlawka330Band0Box0740_6_valid
    · exact cap_relativeHlawka330Band0Box0740_3_valid
    · exact cap_relativeHlawka330Band0Box0740_5_valid
  have hExtra : model_relativeHlawka330Band0Box0741.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0741.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0741,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0741.signs i (model_relativeHlawka330Band0Box0741.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0741 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0741,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0741 valid_relativeHlawka330Band0Box0741
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (533/160 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0740 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0741 p ha hb X h he ht

#print axioms solution
