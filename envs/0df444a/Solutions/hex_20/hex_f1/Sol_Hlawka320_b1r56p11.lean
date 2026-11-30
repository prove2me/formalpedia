-- Prove2me | solution 1 for Hlawka320.b1r56p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:39:49.605664+00:00
-- url     : https://prove2.me/submissions/30084409-8da4-4dd7-a6f5-8337eef4ce49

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

def gridExponentsRelative1041d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112994341511, 10112994341514), (10226378115713, 10226378115716), (10340149653635, 10340149653638),
  (10454307306170, 10454307306173), (10568849443681, 10568849443684), (10683774455636, 10683774455639), (10799080750236, 10799080750239),
  (10914766754061, 10914766754064), (11030830911726, 11030830911729), (11147271685542, 11147271685545), (11264087555188, 11264087555191),
  (11381277017392, 11381277017395), (11498838585619, 11498838585622), (11616770789766, 11616770789769), (11735072175866, 11735072175869),
  (11853741305801, 11853741305804), (11972776757017, 11972776757020), (12092177122253, 12092177122256), (12211941009268, 12211941009271),
  (12332067040586, 12332067040589), (12452553853233, 12452553853236), (12573400098494, 12573400098497), (12694604441666, 12694604441669),
  (12816165561823, 12816165561826), (12938082151581, 12938082151584), (13060352916875, 13060352916878), (13182976576735, 13182976576738),
  (13305951863068, 13305951863071), (13429277520454, 13429277520457), (13552952305929, 13552952305932), (13676974988794, 13676974988797),
  (13801344350409, 13801344350412), (13926059184003, 13926059184006), (14051118294487, 14051118294490), (14176520498267, 14176520498270),
  (14302264623067, 14302264623070), (14428349507746, 14428349507749), (14554774002131, 14554774002134), (14681536966847, 14681536966850),
  (14808637273149, 14808637273152), (14936073802762, 14936073802765), (15063845447721, 15063845447724), (15191951110219, 15191951110222),
  (15320389702449, 15320389702452), (15449160146463, 15449160146466), (15578261374020, 15578261374023), (15707692326444, 15707692326447),
  (15837451954487, 15837451954490), (15967539218191, 15967539218194), (16097953086750, 16097953086753), (16228692538383, 16228692538386),
  (16359756560204, 16359756560207), (16491144148093, 16491144148096), (16622854306576, 16622854306579), (16754886048698, 16754886048701),
  (16887238395910, 16887238395913), (17019910377948, 17019910377951), (17152901032719, 17152901032722), (17286209406191, 17286209406194),
  (17419834552278, 17419834552281), (17553775532737, 17553775532740), (17688031417059, 17688031417062), (17822601282364, 17822601282367),
  (17957484213301, 17957484213304), (18092679301947, 18092679301950), (18228185647707, 18228185647710), (18364002357219, 18364002357222),
  (18500128544259, 18500128544262), (18636563329647, 18636563329650), (18773305841157, 18773305841160), (18910355213423, 18910355213426),
  (19047710587858, 19047710587861), (19185371112559, 19185371112562), (19323335942229, 19323335942232), (19461604238088, 19461604238091),
  (19600175167795, 19600175167798), (19739047905364, 19739047905367), (19878221631086, 19878221631089), (20017695531453, 20017695531456),
  (20157468799076, 20157468799079), (20297540632616, 20297540632619), (20437910236706, 20437910236709), (20578576821878, 20578576821881),
  (20719539604496, 20719539604499), (20860797806679, 20860797806682), (21002350656236, 21002350656239), (21144197386598, 21144197386601),
  (21286337236750, 21286337236753), (21428769451166, 21428769451169), (21571493279741, 21571493279744), (21714507977733, 21714507977736),
  (21857812805696, 21857812805699), (22001407029421, 22001407029424), (22145289919873, 22145289919876), (22289460753133, 22289460753136),
  (22433918810338, 22433918810341), (22578663377626, 22578663377629), (22723693746076, 22723693746079), (22869009211652, 22869009211655),
  (23014609075153, 23014609075156), (23160492642150, 23160492642153), (23306659222942, 23306659222945), (23453108132497, 23453108132500),
  (23599838690401, 23599838690404), (23746850220812, 23746850220815), (23894142052403, 23894142052406), (24041713518317, 24041713518320),
  (24189563956117, 24189563956120), (24337692707739, 24337692707742), (24486099119442, 24486099119445), (24634782541766, 24634782541769),
  (24783742329483, 24783742329486), (24932977841551, 24932977841554), (25082488441073, 25082488441076), (25232273495251, 25232273495254),
  (25382332375342, 25382332375345), (25532664456617, 25532664456620), (25683269118322, 25683269118325), (25834145743627, 25834145743630),
  (25985293719599, 25985293719602), (26136712437148, 26136712437151), (26288401290998, 26288401291001), (26440359679644, 26440359679647),
  (26592587005312, 26592587005315), (26745082673923, 26745082673926), (26897846095056, 26897846095059), (27050876681910, 27050876681913),
  (27204173851269, 27204173851272)
]

def supportGridRelative1041d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1041d320n128[i.val]!⟩

theorem supportGridValidRelative1041d320n128 : supportGridRelative1041d320n128.Valid (1041/721:ℚ) (1041/721:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2081/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2375994405899/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (82180878559/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12375994405899/10000000000000 : ℝ) ^ (2081/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12375994405899/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2081/640:ℚ)) ⟨12375994405899, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14019611977079/10000000000000 : ℝ) ^ (2081/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14019611977079/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2081/640:ℚ)) ⟨14019611977079, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2081/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3196452247/2705300000:ℚ),(3062994999/1352650000:ℚ),(71317/100000:ℚ),(2375994405899/10000000000000:ℚ),(82180878559/500000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560110_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(284689/100000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_0_valid : cap_relativeHlawka320Band1BoxCap560110_0.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_0) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000313/5000000000000:ℚ),(11961/20000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_1_valid : cap_relativeHlawka320Band1BoxCap560110_1.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_1) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997188959873/10000000000000:ℚ),(127393/25000000:ℚ),(56933/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_2_valid : cap_relativeHlawka320Band1BoxCap560110_2.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_2) (p:=(2081/640:ℚ)) (caps:=![⟨(1215426271/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997188959873/10000000000000:ℚ),(127393/25000000:ℚ),(299/500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_3_valid : cap_relativeHlawka320Band1BoxCap560110_3.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_3) (p:=(2081/640:ℚ)) (caps:=![⟨(1215426271/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(1215426271/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1215426271/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994378407297/10000000000000:ℚ),(50953/10000000:ℚ),(50953/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_4_valid : cap_relativeHlawka320Band1BoxCap560110_4.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_4) (p:=(2081/640:ℚ)) (caps:=![⟨(1215426271/10000000000000:ℚ),(1215426271/10000000000000:ℚ)⟩,⟨(1215426271/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(1215426271/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(1208737/50000000:ℚ),(284461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_5_valid : cap_relativeHlawka320Band1BoxCap560110_5.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_5) (p:=(2081/640:ℚ)) (caps:=![⟨(11575678711/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11575678711/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(675541/50000000:ℚ),(284689/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_6_valid : cap_relativeHlawka320Band1BoxCap560110_6.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_6) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973340189937/10000000000000:ℚ),(675003/50000000:ℚ),(1208737/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_7_valid : cap_relativeHlawka320Band1BoxCap560110_7.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_7) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(11575678711/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560110_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(675541/50000000:ℚ),(675541/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560110_8_valid : cap_relativeHlawka320Band1BoxCap560110_8.Valid (2081/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560110_8) (p:=(2081/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110246372733/10000000000000:ℚ),(110246372733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560110 : ChartReplay 128 134 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1041d320n128 (by decide) (1041/721:ℚ) 2853087281414238157608424017412658340560345182053380884160421421554800658549860371634323172568830737709330699171371393307662266780030444557825322597277759509703353706174445445098143036345860525961398765391545424903739801101789869683428650184985340788756700873822171493074835087178729873546899751779388057935332785649347261848373693926520417213045282247913742156284777662676885490311273459456545261343885376383371412008359756194481111584895882627098629551504672516624721893527289243681732986495716943646510058942332636986084190837092436546041255924827994037077094308975593441191021461904795372264275329971525874530859754011168863386464314051870871566303331594669588035555899134678205416963323402580015179600651693338513517824833007399581467512630184629348446945682317070878032603779319709347408534276781313661430433116429835872492338847297884485013564196566206671462838610178488019548903519994377902746569335757746246390815654404151087770143856204165267160641965599843933558539582720101454841999269707128851105492269576573400107987027080709248613560568366970865353183992349253281520989952058205244196064377802735879662733045148251135013966208779402755008337416606252150550822292504337371804630012253190937686826850057967893422289008719208472886302830484682042106836213796751479986474549880993953467930049705846083769732853056333029441982630395272163600956822854071161655768597330032187011997625638717067916301553380345769801855949251920282708726022921352923980239477495199565099791660725372279688737616163525944126404751378509124142000271134854097483778286118486994445138120049034275594005664828824068169067376252419110119396804097114771713297803217712660696540547872741962094510385269512178739459807397569588814977098405724415435753841053579950397970185045018129086571576778080773525893918391619781767441485052376539462033766402894557316444744760231660471885573490396243622380766218477666198687698486772810481598532680976676280056125562573998864871933742397992051123546759297136886497809552707606159672366277362699904209816582104575250472392721163330329566551752979578154572567025208979415217367697998375980987578871205302963405294172170880350448546687404081190606327862917007282313612045188772476306796815313012577866833772713207150992427144579539927940256081330016435508436003724385816043925786821805770322682697890631060479105084712402800339004492476686142056459824903353534581214924028879537028154162111794168513584209792958350741498946237764264922612377090865487883668493535613311851799900851000072925931447964378916319721786748147916137089433583999566021547791647464499633821944495207282220652531218652988796741963528942868474679670937924773221081279054005022350510983819075296754557857270344443370305886491251826642886862208951360959888118138134682832282506715106034921436816085917190629462913644721135554528875341605085294601671860208620459330492866007473458757453715543467975179747766527701978476472474013495661297362401921593252441229950143974062995687806640299032127493890926100375450116430497127138517926909592309751365862052348431347959851441059742242100002110846954570814782047491747923309573866550089844082611596767259309618425749628878272556408524213936297440134333877765989266936702343382081820474286561926741303780754539064791389493206328795577278093448470579444593237809114980739167423044728951276694584798568659342029017626838703512072580559030410120340535261001269607925239157254674200939397022899872990039066508147190215213168742626280632715103498 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560110_0,cap_relativeHlawka320Band1BoxCap560110_1,cap_relativeHlawka320Band1BoxCap560110_2,cap_relativeHlawka320Band1BoxCap560110_3,cap_relativeHlawka320Band1BoxCap560110_4,cap_relativeHlawka320Band1BoxCap560110_5,cap_relativeHlawka320Band1BoxCap560110_6,cap_relativeHlawka320Band1BoxCap560110_7,cap_relativeHlawka320Band1BoxCap560110_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560110_0 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550460655108259892417993499673085417833203049037223523344588916797204428609112515398261392434786635930022937297564440478498394971413764629765134035071972092671755484345521310134367347706301118245089269658586853191048588833483122569427932870811904 (-27656985723717859349179713/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_1 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550266266859383392803222453113454239654482155318341643380719383526666544838402182789317191618479458959125643135326645392794674036424067326325052792146828368736700460675120327220601408423761554609133247643861391026114990295824047460198316162883840 (-27655471332789209648968551/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_2 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550335082852084548586358216935267039653378125102562600210462134228486070736748272770270277379382717349336794466503079656079877011754182673537620136270802642497264987461860235359541952719988336992571845518232869461031506828452441853041269031604353 (-27656008112789099219418213/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_3 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550423303808663584971994284156153696425789424494643799435160010441176043104007758432944164912434880780173060072934099076395329244237962934834299977524151319216789847147046833390865075929088646391066737769226987127523214766414666412058994784346243 (-13828347132728624661368949/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_4 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550396527563206371911416631778814628030289222816361086646358466102336864872748854887137615563248824873378201826126106691148505265378507709002253291582154217155289483007294779953082747503402704938119496862548174648947493132016853167536888004419844 (-2765648583678574239404721/676325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_5 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550403586281609791964816804299267381451659679246036836414079768321550690563679259737418936106275326097183892198900686409349175013731854556761442897131114485612105554870351440180467621460569439357763498426167011794680200144021967220653198860296452 (-27656541084789129358531449/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_6 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550306535415293855553639378746340934098800350421281850621062795123499410661806552039263148685534204273270231686502152328794185177563393304562587927142752717148442022443666900195836352813186436077758533461941727666796340033285783524956131462684928 (-13827892516534317954663897/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_7 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550222742437049274836694717457654248170583812766787605527004764175889545267964915844884070931870977254251483999893831553313662654646301249514307757279701023339445868536850620115831764803663115871223415963361493020944578991861799918093246129709312 (-27655132387994778986598081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_8 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3549894472960887554564347132817871464104379206485519889054533005327662932814755270072139939794214845899120696352995967653034083603611418562063896980041282356454159905073187276586991063530504365941312584265693115226609458523621810981594291844620544 (-221220605817625212000993/54106000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_9 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3549229468755864054415134358332701436500139575744051684456243111520191926581866829138488709350066699686569079395734535533818700046288383157969167538878916150554549659963067878527879292386199066041347050699668709071155553586900521751484665880313984 (-27647395392923729461076919/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_10 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3548479238991371219444328209908892494792484066835962193160187299931249405936025125288580412352744562044632205725563204608777804541845055270059359148417868723240534708786766347958574083384635504381968395690738244434179716485379070274099905064042624 (-27641551028892420836898081/6763250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_11 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550144627689845953169261010539598821548010955806004572450995693229257491175404410133780763791137577676879312724418619053811095459751138706179919402431285883355385847041557816933942482144316649050371559699763514107864654011657317453248966735646848 (-13827262023040297993338897/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_12 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550017310289267856685299099754244366176601720079126171820173880819395059399000815246454735694841237421422950851932472289463987488082771422911079234447011439189982522082765259639320244726739288248957014306563731313610280132705753322342683127373954 (-13826766150618497144523603/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_13 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3549411823322444546711356908084410172389590808255550476854198566278889750713490664963429257165610659307749770270746879022421041678197873278979179978418031394929145989168813740657768253612841533734609410887457119141949765324473911205899564897587330 (-1105952643380656311471/270530000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_14 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550463572364574541405437901361533567729904192977511162376866610132019552142103798133534519870367331547733316286580481160311012545544494522499564915090767084278046892556483073842729784236693901066860526500971200492616708751681885805701860855324934 (-13828504261660862677120287/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_15 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3547060358451462352582320402800025593509695878785438628946579589828520767534409349114645050776440523800516623398830127579097815748932384025731539042502030742216119900806795980412026919915806587368787167329955655070459870632702457173131189684203650 (-13815249059262018085735581/3381625000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560110_16 : ReplayLeaf 134 9 := (decodeReplayLeaf 16 3550368709440494216942668055664622885789195105850192294175447437546723874300709292080697189462402050323496119160879778639484009955420312849741098631442180580954064107780079789256459550700873150537765138385880874778577108117060804617914041845358856 (-13828134656490676339136103/3381625000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560110 : ChartTree 134 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560110_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560110_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560110_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap560110_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560110_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560110_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560110_6))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560110_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560110_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560110_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560110_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap560110_11)))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560110_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560110_13)))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560110_14)
        (.leaf leaf_relativeHlawka320Band1BoxCap560110_15)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560110_16)

private def supportIndex_relativeHlawka320Band1BoxCap560110 {n : ℕ} (start : ℕ) (h : start+n≤134)
    (j : Fin n) : Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560110_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560110.support (supportIndex_relativeHlawka320Band1BoxCap560110 0 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560110_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560110.support (supportIndex_relativeHlawka320Band1BoxCap560110 64 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560110_through134 : ∀ j : Fin 6, ((model_relativeHlawka320Band1BoxCap560110.support (supportIndex_relativeHlawka320Band1BoxCap560110 128 (by decide) j)).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560110 : ∀ j, ((model_relativeHlawka320Band1BoxCap560110.support j).witness).Valid supportGridRelative1041d320n128 (1041/721:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560110 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560110_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560110 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560110_through128 a
    rwa [hEq] at hValid
  by_cases ht134 : j.val<134
  · let a : Fin 6 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560110 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560110_through134 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560110_0_valid : leaf_relativeHlawka320Band1BoxCap560110_0.Valid model_relativeHlawka320Band1BoxCap560110 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560110_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_1_valid : leaf_relativeHlawka320Band1BoxCap560110_1.Valid model_relativeHlawka320Band1BoxCap560110 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560110_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_2_valid : leaf_relativeHlawka320Band1BoxCap560110_2.Valid model_relativeHlawka320Band1BoxCap560110 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560110_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_3_valid : leaf_relativeHlawka320Band1BoxCap560110_3.Valid model_relativeHlawka320Band1BoxCap560110 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560110_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_4_valid : leaf_relativeHlawka320Band1BoxCap560110_4.Valid model_relativeHlawka320Band1BoxCap560110 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560110_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_5_valid : leaf_relativeHlawka320Band1BoxCap560110_5.Valid model_relativeHlawka320Band1BoxCap560110 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560110_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_6_valid : leaf_relativeHlawka320Band1BoxCap560110_6.Valid model_relativeHlawka320Band1BoxCap560110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560110_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_7_valid : leaf_relativeHlawka320Band1BoxCap560110_7.Valid model_relativeHlawka320Band1BoxCap560110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560110_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_8_valid : leaf_relativeHlawka320Band1BoxCap560110_8.Valid model_relativeHlawka320Band1BoxCap560110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560110_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_9_valid : leaf_relativeHlawka320Band1BoxCap560110_9.Valid model_relativeHlawka320Band1BoxCap560110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560110_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_10_valid : leaf_relativeHlawka320Band1BoxCap560110_10.Valid model_relativeHlawka320Band1BoxCap560110 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560110_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_11_valid : leaf_relativeHlawka320Band1BoxCap560110_11.Valid model_relativeHlawka320Band1BoxCap560110 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560110_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_12_valid : leaf_relativeHlawka320Band1BoxCap560110_12.Valid model_relativeHlawka320Band1BoxCap560110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560110_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_13_valid : leaf_relativeHlawka320Band1BoxCap560110_13.Valid model_relativeHlawka320Band1BoxCap560110 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560110_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_14_valid : leaf_relativeHlawka320Band1BoxCap560110_14.Valid model_relativeHlawka320Band1BoxCap560110 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560110_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_15_valid : leaf_relativeHlawka320Band1BoxCap560110_15.Valid model_relativeHlawka320Band1BoxCap560110 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560110_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560110_16_valid : leaf_relativeHlawka320Band1BoxCap560110_16.Valid model_relativeHlawka320Band1BoxCap560110 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560110) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560110_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560110 : tree_relativeHlawka320Band1BoxCap560110.Valid model_relativeHlawka320Band1BoxCap560110 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560110_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560110_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560110_2_valid,⟨leaf_relativeHlawka320Band1BoxCap560110_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560110_4_valid,leaf_relativeHlawka320Band1BoxCap560110_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560110_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560110_7_valid,leaf_relativeHlawka320Band1BoxCap560110_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560110_9_valid,leaf_relativeHlawka320Band1BoxCap560110_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560110_11_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560110_12_valid,leaf_relativeHlawka320Band1BoxCap560110_13_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560110_14_valid,leaf_relativeHlawka320Band1BoxCap560110_15_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560110_16_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560110 (p : ℝ) (hpa : (2081/640 : ℝ)≤p) (hpb : p≤(1041/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560110.orders model_relativeHlawka320Band1BoxCap560110.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560110,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560110.orders model_relativeHlawka320Band1BoxCap560110.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560110.orders model_relativeHlawka320Band1BoxCap560110.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560110.caps j).Valid (2081/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560110_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560110_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560110.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560110.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560110,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560110.signs i (model_relativeHlawka320Band1BoxCap560110.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560110 p (2081/640 : ℝ) (1041/320:ℚ) (1041/721:ℚ) supportGridRelative1041d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1041d320n128,support_relativeHlawka320Band1BoxCap560110,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560110 valid_relativeHlawka320Band1BoxCap560110
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2081/640 : ℝ)≤p) (hb : p≤(1041/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3196452247/2705300000 : ℝ) (3062994999/1352650000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560110 p ha hb X h he ht

#print axioms solution
