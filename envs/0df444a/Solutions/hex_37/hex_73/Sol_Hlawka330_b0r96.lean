-- Prove2me | solution 1 for Hlawka330.b0r96
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:56:25.005465+00:00
-- url     : https://prove2.me/submissions/d934a471-50ed-4100-a672-55812994048c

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

def gridExponentsRelative1071d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111599114422, 10111599114425), (10223567463082, 10223567463085), (10335903413239, 10335903413242),
  (10448605351804, 10448605351807), (10561671684956, 10561671684959), (10675100837760, 10675100837763), (10788891253815, 10788891253818),
  (10903041394892, 10903041394895), (11017549740592, 11017549740595), (11132414788011, 11132414788014), (11247635051413, 11247635051416),
  (11363209061911, 11363209061914), (11479135367157, 11479135367160), (11595412531039, 11595412531042), (11712039133389, 11712039133392),
  (11829013769691, 11829013769694), (11946335050805, 11946335050808), (12064001602692, 12064001602695), (12182012066146, 12182012066149),
  (12300365096536, 12300365096539), (12419059363553, 12419059363556), (12538093550957, 12538093550960), (12657466356342, 12657466356345),
  (12777176490896, 12777176490899), (12897222679171, 12897222679174), (13017603658857, 13017603658860), (13138318180564, 13138318180567),
  (13259365007607, 13259365007610), (13380742915795, 13380742915798), (13502450693226, 13502450693229), (13624487140085, 13624487140088),
  (13746851068454, 13746851068457), (13869541302113, 13869541302116), (13992556676356, 13992556676359), (14115896037810, 14115896037813),
  (14239558244251, 14239558244254), (14363542164433, 14363542164436), (14487846677914, 14487846677917), (14612470674891, 14612470674894),
  (14737413056031, 14737413056034), (14862672732315, 14862672732318), (14988248624879, 14988248624882), (15114139664861, 15114139664864),
  (15240344793247, 15240344793250), (15366862960727, 15366862960730), (15493693127551, 15493693127554), (15620834263382, 15620834263385),
  (15748285347165, 15748285347168), (15876045366984, 15876045366987), (16004113319933, 16004113319936), (16132488211986, 16132488211989),
  (16261169057866, 16261169057869), (16390154880922, 16390154880925), (16519444713006, 16519444713009), (16649037594352, 16649037594355),
  (16778932573458, 16778932573461), (16909128706972, 16909128706975), (17039625059575, 17039625059578), (17170420703874, 17170420703877),
  (17301514720287, 17301514720290), (17432906196944, 17432906196947), (17564594229573, 17564594229576), (17696577921404, 17696577921407),
  (17828856383064, 17828856383067), (17961428732479, 17961428732482), (18094294094776, 18094294094779), (18227451602188, 18227451602191),
  (18360900393959, 18360900393962), (18494639616254, 18494639616257), (18628668422066, 18628668422069), (18762985971129, 18762985971132),
  (18897591429828, 18897591429831), (19032483971118, 19032483971121), (19167662774435, 19167662774438), (19303127025615, 19303127025618),
  (19438875916816, 19438875916819), (19574908646432, 19574908646435), (19711224419019, 19711224419022), (19847822445218, 19847822445221),
  (19984701941676, 19984701941679), (20121862130975, 20121862130978), (20259302241557, 20259302241560), (20397021507654, 20397021507657),
  (20535019169212, 20535019169215), (20673294471831, 20673294471834), (20811846666686, 20811846666689), (20950675010468, 20950675010471),
  (21089778765314, 21089778765317), (21229157198742, 21229157198745), (21368809583589, 21368809583592), (21508735197948, 21508735197951),
  (21648933325102, 21648933325105), (21789403253471, 21789403253474), (21930144276543, 21930144276546), (22071155692823, 22071155692826),
  (22212436805772, 22212436805775), (22353986923746, 22353986923749), (22495805359949, 22495805359952), (22637891432369, 22637891432372),
  (22780244463728, 22780244463731), (22922863781429, 22922863781432), (23065748717499, 23065748717502), (23208898608544, 23208898608547),
  (23352312795691, 23352312795694), (23495990624544, 23495990624547), (23639931445129, 23639931445132), (23784134611849, 23784134611852),
  (23928599483434, 23928599483437), (24073325422895, 24073325422898), (24218311797479, 24218311797482), (24363557978617, 24363557978620),
  (24509063341887, 24509063341890), (24654827266963, 24654827266966), (24800849137576, 24800849137579), (24947128341467, 24947128341470),
  (25093664270346, 25093664270349), (25240456319851, 25240456319854), (25387503889506, 25387503889509), (25534806382679, 25534806382682),
  (25682363206545, 25682363206548), (25830173772042, 25830173772045), (25978237493838, 25978237493841), (26126553790285, 26126553790288),
  (26275122083390, 26275122083393), (26423941798769, 26423941798772), (26573012365617, 26573012365620), (26722333216666, 26722333216669),
  (26871903788157, 26871903788160)
]

def supportGridRelative1071d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1071d320n128[i.val]!⟩

theorem supportGridValidRelative1071d320n128 : supportGridRelative1071d320n128.Valid (1071/751:ℚ) (1071/751:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (107/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (92138853961/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1586151992223/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (492138853961/400000000000 : ℝ) ^ (107/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(492138853961/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(107/32:ℚ)) ⟨492138853961, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (217025364707/156250000000 : ℝ) ^ (107/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(217025364707/156250000000:ℚ)) (y:=(3:ℚ)) (p:=(107/32:ℚ)) ⟨217025364707, 156250000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (107/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(142957601/117700000:ℚ),(516510831/235400000:ℚ),(22401/31250:ℚ),(92138853961/400000000000:ℚ),(1586151992223/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0960_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(563/1250000:ℚ),(114281/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_0_valid : cap_relativeHlawka330Band0Box0960_0.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_0) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(941290787/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(114281/50000000:ℚ),(114281/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_1_valid : cap_relativeHlawka330Band0Box0960_1.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_1) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249942649331/250000000000:ℚ),(103021/25000000:ℚ),(228547/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_2_valid : cap_relativeHlawka330Band0Box0960_2.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_2) (p:=(107/32:ℚ)) (caps:=![⟨(941290787/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(228409/100000000:ℚ),(1042409/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_3_valid : cap_relativeHlawka330Band0Box0960_3.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_3) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(1042409/50000000:ℚ),(228409/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_4_valid : cap_relativeHlawka330Band0Box0960_4.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_4) (p:=(107/32:ℚ)) (caps:=![⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(114281/50000000:ℚ),(115669/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_5_valid : cap_relativeHlawka330Band0Box0960_5.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_5) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115669/10000000:ℚ),(114281/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_6_valid : cap_relativeHlawka330Band0Box0960_6.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_6) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(1042409/50000000:ℚ),(14449/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_7_valid : cap_relativeHlawka330Band0Box0960_7.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_7) (p:=(107/32:ℚ)) (caps:=![⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(14449/1250000:ℚ),(1042409/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_8_valid : cap_relativeHlawka330Band0Box0960_8.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_8) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0960_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115669/10000000:ℚ),(115669/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0960_9_valid : cap_relativeHlawka330Band0Box0960_9.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0960_9) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0960 : ChartReplay 128 67 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1071d320n128 (by decide) (1071/751:ℚ) 1931427019757512980017164496548163489749874549558943943392667011827143696016043398956837258885784802539722223152919249538303574282111191609732007257444042125685287976920639859812336597668764568830109189319733280191034433417513066872625219753707955533038654108497353566274375739509701338165870135057853927132917358387541025196735164663195573116684938886918060448327264333418699909931321896366608560663681249185509587944389824573048779064753656782959991648776509719783783616343648810592280926785237205384535345984260430694868369063975633292843628078110776179683766448265674411586342712113290051527405332679628448140805383180268194113366292595961159593788838971920246360626176476688806604659899659624155441205591530102882923868665715416678396729014603994933023298624011438528793216957271798039407209557353373440381864597463329984774765810735784523714012291528215533896065474536910677592016105861801918429221484796153161118214179509918904603697297535845755979547160760863689866065194347745329899109565711389601342412710409110994926046128058921733682710318507140897212957036891718379654169750041961082783899884640924444626197798881519081279715184800538239928930143211079158606836798032718790692082039359854352980504741043140823311171596436310721485696403365245454882402471110022805671241796905712832694195936385739317550737937977026393651273409142487148484734427659177007821417144523683569609004558098899389001775426845886629909607274480404752185186822534773898754267344982097538881547322725845658477100782012486140543029620612271295010617301200737862983301484858346680244490519288766568043390638582337135789969425208948113635330789743756734127494253033587436592660751922651870307839926219327381291377262815723673543002298102812486461806793 j.val
  caps := ![cap_relativeHlawka330Band0Box0960_0,cap_relativeHlawka330Band0Box0960_1,cap_relativeHlawka330Band0Box0960_2,cap_relativeHlawka330Band0Box0960_3,cap_relativeHlawka330Band0Box0960_4,cap_relativeHlawka330Band0Box0960_5,cap_relativeHlawka330Band0Box0960_6,cap_relativeHlawka330Band0Box0960_7,cap_relativeHlawka330Band0Box0960_8,cap_relativeHlawka330Band0Box0960_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0960_0 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3722584169371766494931610141426515085066433129796606231941258892552771563119302261779614876241095249721603495984584684618817970264398970997467538683353007912009973606944321525306467527273795277720344451532431004731440435839112551956602109657247873 (-50464466562435881847/11770000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_1 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3722368995671649912964759941025311074551548918025254723652747157963151733691660524520047244265431677111798048160012167624742790687220670555796021783725349161858785865338200604707739475442159473193579415162632702382885475536128398128170136882282754 (-7884617108988647336457/1839062500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_2 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3722591019714719760781991730365805739360045196093979630918802048711060337510836483895387882539214282201671274318115222363837366175778008228766156950513199447998254189740342482732021814720943137263916374719848074911668395821233380189479025378754818 (-1971271854659992388541/459765625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_3 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3718129753402083577919683243868275090303654337127496388826538253654707418330257054741798639332826351953459177369922782915908069056663944309145462408285240121989632081145174985009178631499832073599895885163721302615594477194013287272694826941186305 (-315025507759940834663127/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_4 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3722485191032528445419030000691503466704783424308147765142412619103897337619429790555303189897719719864368721772387459931377801712174535024308524562556870381535435099001456635465012851632582600516098885148458329877289122796626769549260776804876545 (-315394537830268307851233/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_5 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3721357671467019093998806377004814753495193682523693116040278699408534334440562213910348105393681845889702431040308152981811703349999912236307763907986842402982118558621491917229777250852220552714254770519212826894140909747514092085214215969017986 (-315299002751405772075627/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_6 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3722187891357775741221538552060169857327132217425909436635359641721258016642595507848363316188413335682405254961447251856580704987566137519213111462052859028476415888417625143950177906857618445115745649626087348689811470770618509693247311023866117 (-39421167507503526614103/9195312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_7 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3720374321666688680534844239125940172057963696243489405717724790860551688190678346421509750808053591765381499758402287197881561970821601838616670921349129118634342882542453992725109848306574460485620205354823425502198758084340020565172572435939589 (-315215685895973910338733/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_8 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3721635461990170237532601636199384033598684108240239275772740635086303378666483949532338329902584230328715473155567179911019421077922116730308317859729784629861883383733802051313002615980757887234002471308304463370520969114019518808629500779430016 (-31532254512311660276343/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_9 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3714239904670027794601239581825278195076207513611227728766992836311286180185390658407124924761378594189516297200271877710514105085035179276991555996180528087999575788208845797191369337692882689635089440343566817838585814499845270747447436507922560 (-314695937055736057669377/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_10 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3721016691088344016545185490682098289551714620758038991911529117672315243872448205035538704643400965489884227374687660512101331721138745038487313238604887516755055827439844396222645055303169141686247234985229551658676711616439017370452536287576192 (-315270117333842492548443/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_11 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3717545338402745379878296540456760891625113616033778743410032404610202407643161220686363902675535881478467642042262674501643044450300512991540619585991887856134789248971580267792193831274659944597916513379739957122847730726634585764838721713410176 (-314975995564824286932483/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0960_12 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3720053267190517931299943659575434674197229755306954260136689591896344320875141466844150086479456250955681828303624223966547861813130287885158003462604070107401696516063289809121680672222998022116652071949909155145048312316498705456091736024715392 (-50430157281361688733/11770000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0960 : ChartTree 67 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0960_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0960_1)
                  (.leaf leaf_relativeHlawka330Band0Box0960_2)))
              (.leaf leaf_relativeHlawka330Band0Box0960_3))
            (.leaf leaf_relativeHlawka330Band0Box0960_4))
          (.leaf leaf_relativeHlawka330Band0Box0960_5))
        (.leaf leaf_relativeHlawka330Band0Box0960_6))
      (.leaf leaf_relativeHlawka330Band0Box0960_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0960_8)
            (.leaf leaf_relativeHlawka330Band0Box0960_9))
          (.leaf leaf_relativeHlawka330Band0Box0960_10))
        (.leaf leaf_relativeHlawka330Band0Box0960_11))
      (.leaf leaf_relativeHlawka330Band0Box0960_12))

private def supportIndex_relativeHlawka330Band0Box0960 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0960_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0960.support (supportIndex_relativeHlawka330Band0Box0960 0 (by decide) j)).witness).Valid supportGridRelative1071d320n128 (1071/751:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0960_through67 : ∀ j : Fin 3, ((model_relativeHlawka330Band0Box0960.support (supportIndex_relativeHlawka330Band0Box0960 64 (by decide) j)).witness).Valid supportGridRelative1071d320n128 (1071/751:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0960 : ∀ j, ((model_relativeHlawka330Band0Box0960.support j).witness).Valid supportGridRelative1071d320n128 (1071/751:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0960 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0960_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0960 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0960_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0960_0_valid : leaf_relativeHlawka330Band0Box0960_0.Valid model_relativeHlawka330Band0Box0960 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0960_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_1_valid : leaf_relativeHlawka330Band0Box0960_1.Valid model_relativeHlawka330Band0Box0960 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0960_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_2_valid : leaf_relativeHlawka330Band0Box0960_2.Valid model_relativeHlawka330Band0Box0960 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0960_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_3_valid : leaf_relativeHlawka330Band0Box0960_3.Valid model_relativeHlawka330Band0Box0960 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0960_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_4_valid : leaf_relativeHlawka330Band0Box0960_4.Valid model_relativeHlawka330Band0Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0960_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_5_valid : leaf_relativeHlawka330Band0Box0960_5.Valid model_relativeHlawka330Band0Box0960 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0960_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_6_valid : leaf_relativeHlawka330Band0Box0960_6.Valid model_relativeHlawka330Band0Box0960 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0960_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_7_valid : leaf_relativeHlawka330Band0Box0960_7.Valid model_relativeHlawka330Band0Box0960 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0960_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_8_valid : leaf_relativeHlawka330Band0Box0960_8.Valid model_relativeHlawka330Band0Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0960_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_9_valid : leaf_relativeHlawka330Band0Box0960_9.Valid model_relativeHlawka330Band0Box0960 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0960_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_10_valid : leaf_relativeHlawka330Band0Box0960_10.Valid model_relativeHlawka330Band0Box0960 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0960_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_11_valid : leaf_relativeHlawka330Band0Box0960_11.Valid model_relativeHlawka330Band0Box0960 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0960_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0960_12_valid : leaf_relativeHlawka330Band0Box0960_12.Valid model_relativeHlawka330Band0Box0960 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0960) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0960_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0960 : tree_relativeHlawka330Band0Box0960.Valid model_relativeHlawka330Band0Box0960 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0960_0_valid,⟨leaf_relativeHlawka330Band0Box0960_1_valid,leaf_relativeHlawka330Band0Box0960_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0960_3_valid⟩,leaf_relativeHlawka330Band0Box0960_4_valid⟩,leaf_relativeHlawka330Band0Box0960_5_valid⟩,leaf_relativeHlawka330Band0Box0960_6_valid⟩,leaf_relativeHlawka330Band0Box0960_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0960_8_valid,leaf_relativeHlawka330Band0Box0960_9_valid⟩,leaf_relativeHlawka330Band0Box0960_10_valid⟩,leaf_relativeHlawka330Band0Box0960_11_valid⟩,leaf_relativeHlawka330Band0Box0960_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0960 (p : ℝ) (hpa : (107/32 : ℝ)≤p) (hpb : p≤(1071/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (142957601/117700000 : ℝ) (516510831/235400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0960.orders model_relativeHlawka330Band0Box0960.signs := by
    simpa only [model_relativeHlawka330Band0Box0960,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0960.orders model_relativeHlawka330Band0Box0960.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0960.orders model_relativeHlawka330Band0Box0960.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0960.caps j).Valid (107/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0960_0_valid
    · exact cap_relativeHlawka330Band0Box0960_1_valid
    · exact cap_relativeHlawka330Band0Box0960_2_valid
    · exact cap_relativeHlawka330Band0Box0960_3_valid
    · exact cap_relativeHlawka330Band0Box0960_4_valid
    · exact cap_relativeHlawka330Band0Box0960_5_valid
    · exact cap_relativeHlawka330Band0Box0960_6_valid
    · exact cap_relativeHlawka330Band0Box0960_7_valid
    · exact cap_relativeHlawka330Band0Box0960_8_valid
    · exact cap_relativeHlawka330Band0Box0960_9_valid
  have hExtra : model_relativeHlawka330Band0Box0960.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0960.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0960,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0960.signs i (model_relativeHlawka330Band0Box0960.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0960 p (107/32 : ℝ) (1071/320:ℚ) (1071/751:ℚ) supportGridRelative1071d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1071d320n128,support_relativeHlawka330Band0Box0960,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0960 valid_relativeHlawka330Band0Box0960
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (107/32 : ℝ)≤p) (hb : p≤(1071/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (142957601/117700000 : ℝ) (516510831/235400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0960 p ha hb X h he ht

#print axioms solution
