-- Prove2me | solution 1 for Hlawka320.b0r56p33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:47:49.329133+00:00
-- url     : https://prove2.me/submissions/11f70f6c-1ef5-4e7a-baaa-393309be33d3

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

def gridExponentsRelative411d128n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113660864568, 10113660864571), (10227720946783, 10227720946786), (10342178561738, 10342178561741),
  (10457032044467, 10457032044470), (10572279749560, 10572279749563), (10687920050787, 10687920050790), (10803951340734, 10803951340737),
  (10920372030448, 10920372030451), (11037180549087, 11037180549090), (11154375343585, 11154375343588), (11271954878324, 11271954878327),
  (11389917634813, 11389917634816), (11508262111375, 11508262111378), (11626986822843, 11626986822846), (11746090300264, 11746090300267),
  (11865571090609, 11865571090612), (11985427756490, 11985427756493), (12105658875888, 12105658875891), (12226263041881, 12226263041884),
  (12347238862383, 12347238862386), (12468584959888, 12468584959891), (12590299971221, 12590299971224), (12712382547294, 12712382547297),
  (12834831352868, 12834831352871), (12957645066319, 12957645066322), (13080822379414, 13080822379417), (13204361997087, 13204361997090),
  (13328262637221, 13328262637224), (13452523030440, 13452523030443), (13577141919898, 13577141919901), (13702118061080, 13702118061083),
  (13827450221602, 13827450221605), (13953137181018, 13953137181021), (14079177730631, 14079177730634), (14205570673308, 14205570673311),
  (14332314823299, 14332314823302), (14459409006059, 14459409006062), (14586852058077, 14586852058080), (14714642826705, 14714642826708),
  (14842780169990, 14842780169993), (14971262956516, 14971262956519), (15100090065242, 15100090065245), (15229260385345, 15229260385348),
  (15358772816073, 15358772816076), (15488626266588, 15488626266591), (15618819655828, 15618819655831), (15749351912355, 15749351912358),
  (15880221974224, 15880221974227), (16011428788838, 16011428788841), (16142971312816, 16142971312819), (16274848511860, 16274848511863),
  (16407059360630, 16407059360633), (16539602842609, 16539602842612), (16672477949986, 16672477949989), (16805683683530, 16805683683533),
  (16939219052471, 16939219052474), (17073083074386, 17073083074389), (17207274775077, 17207274775080), (17341793188465, 17341793188468),
  (17476637356476, 17476637356479), (17611806328932, 17611806328935), (17747299163447, 17747299163450), (17883114925319, 17883114925322),
  (18019252687430, 18019252687433), (18155711530145, 18155711530148), (18292490541212, 18292490541215), (18429588815664, 18429588815667),
  (18567005455727, 18567005455730), (18704739570724, 18704739570727), (18842790276983, 18842790276986), (18981156697749, 18981156697752),
  (19119837963091, 19119837963094), (19258833209820, 19258833209823), (19398141581401, 19398141581404), (19537762227867, 19537762227870),
  (19677694305741, 19677694305744), (19817936977952, 19817936977955), (19958489413754, 19958489413757), (20099350788652, 20099350788655),
  (20240520284321, 20240520284324), (20381997088531, 20381997088534), (20523780395075, 20523780395078), (20665869403693, 20665869403696),
  (20808263320003, 20808263320006), (20950961355426, 20950961355429), (21093962727122, 21093962727125), (21237266657917, 21237266657920),
  (21380872376237, 21380872376240), (21524779116045, 21524779116048), (21668986116770, 21668986116773), (21813492623249, 21813492623252),
  (21958297885661, 21958297885664), (22103401159464, 22103401159467), (22248801705337, 22248801705340), (22394498789118, 22394498789121),
  (22540491681745, 22540491681748), (22686779659201, 22686779659204), (22833362002451, 22833362002454), (22980237997391, 22980237997394),
  (23127406934791, 23127406934794), (23274868110239, 23274868110242), (23422620824089, 23422620824092), (23570664381409, 23570664381412),
  (23718998091925, 23718998091928), (23867621269975, 23867621269978), (24016533234455, 24016533234458), (24165733308769, 24165733308772),
  (24315220820784, 24315220820787), (24464995102777, 24464995102780), (24615055491391, 24615055491394), (24765401327586, 24765401327589),
  (24916031956594, 24916031956597), (25066946727875, 25066946727878), (25218144995067, 25218144995070), (25369626115951, 25369626115954),
  (25521389452398, 25521389452401), (25673434370331, 25673434370334), (25825760239685, 25825760239688), (25978366434359, 25978366434362),
  (26131252332183, 26131252332186), (26284417314868, 26284417314871), (26437860767978, 26437860767981), (26591582080878, 26591582080881),
  (26745580646706, 26745580646709), (26899855862329, 26899855862332), (27054407128308, 27054407128311), (27209233848857, 27209233848860),
  (27364335431814, 27364335431817)
]

def supportGridRelative411d128n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative411d128n128[i.val]!⟩

theorem supportGridValidRelative411d128n128 : supportGridRelative411d128n128.Valid (411/283:ℚ) (411/283:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1027/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1205361428447/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (835646849067/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6205361428447/5000000000000 : ℝ) ^ (1027/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6205361428447/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1027/320:ℚ)) ⟨6205361428447, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3520504138757/2500000000000 : ℝ) ^ (1027/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3520504138757/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(1027/320:ℚ)) ⟨3520504138757, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1027/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(59889827/51350000:ℚ),(147786453/64187500:ℚ),(709413/1000000:ℚ),(1205361428447/5000000000000:ℚ),(835646849067/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560330_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000291/625000000000:ℚ),(68109/100000000:ℚ),(157433/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_0_valid : cap_relativeHlawka320Band0BoxCap560330_0.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_0) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(1366241367/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1366241367/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000291/625000000000:ℚ),(157433/50000000:ℚ),(157433/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_1_valid : cap_relativeHlawka320Band0BoxCap560330_1.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_1) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499228885539/2500000000000:ℚ),(561623/100000000:ℚ),(314837/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_2_valid : cap_relativeHlawka320Band0BoxCap560330_2.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_2) (p:=(1027/320:ℚ)) (caps:=![⟨(1366241367/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1366241367/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(625000000291/625000000000:ℚ),(157433/50000000:ℚ),(68109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_3_valid : cap_relativeHlawka320Band0BoxCap560330_3.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_3) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499228885539/2500000000000:ℚ),(561623/100000000:ℚ),(68103/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_4_valid : cap_relativeHlawka320Band0BoxCap560330_4.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_4) (p:=(1027/320:ℚ)) (caps:=![⟨(1366241367/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1366241367/10000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996915844467/5000000000000:ℚ),(561571/100000000:ℚ),(561571/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_5_valid : cap_relativeHlawka320Band0BoxCap560330_5.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_5) (p:=(1027/320:ℚ)) (caps:=![⟨(1366241367/10000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(1366241367/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499228885539/2500000000000:ℚ),(314837/100000000:ℚ),(561623/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_6_valid : cap_relativeHlawka320Band0BoxCap560330_6.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_6) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1366241367/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311612404833/312500000000:ℚ),(314593/100000000:ℚ),(258711/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_7_valid : cap_relativeHlawka320Band0BoxCap560330_7.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_7) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4675453119/400000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(4675453119/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000291/625000000000:ℚ),(157433/50000000:ℚ),(362747/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_8_valid : cap_relativeHlawka320Band0BoxCap560330_8.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_8) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4675453119/400000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(4675453119/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(311612404833/312500000000:ℚ),(258711/10000000:ℚ),(314593/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_9_valid : cap_relativeHlawka320Band0BoxCap560330_9.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_9) (p:=(1027/320:ℚ)) (caps:=![⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000291/625000000000:ℚ),(362747/25000000:ℚ),(157433/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_10_valid : cap_relativeHlawka320Band0BoxCap560330_10.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_10) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(6318523097/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(311612404833/312500000000:ℚ),(258711/10000000:ℚ),(289947/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_11_valid : cap_relativeHlawka320Band0BoxCap560330_11.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_11) (p:=(1027/320:ℚ)) (caps:=![⟨(6318523097/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6318523097/5000000000000:ℚ),(4675453119/400000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(4675453119/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004093/10000000000000:ℚ),(362747/25000000:ℚ),(362747/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_12_valid : cap_relativeHlawka320Band0BoxCap560330_12.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_12) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4675453119/400000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(4675453119/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560330_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311612404833/312500000000:ℚ),(289947/20000000:ℚ),(258711/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560330_13_valid : cap_relativeHlawka320Band0BoxCap560330_13.Valid (1027/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560330_13) (p:=(1027/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4675453119/400000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(6318523097/5000000000000:ℚ)⟩,⟨(4675453119/400000000000:ℚ),(4675453119/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560330 : ChartReplay 128 106 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative411d128n128 (by decide) (411/283:ℚ) 89990185917125597204892013292817486397451440603014062578604988601759555263494705085170363804444985369857789057439156022172808304379514937978982434185838208515044276129458890693929627660927541373809339655576141113846392461712428560204059527528346665858722681517773849965873931711875887997320770904524817304690070777960461990022625713976841952209345000352983909782750440506867158847360339411351550364187703878471645444759284856457708436424967381805329236617913745171413819510955315463764976077807052876471813636100517211314030794899783165186781568868458840792595483801222195976605824281707779456572214829163432872007954083992499834567165487473018757196915486024970228087437751870600715386764281002101774393992788000836067635768729408927669713679959013977850081200873185136344418318068541906326658567229446775542857986502991586675532531735472806618747148747612341549214665520878621324416206515361665046191369892977849959020038706613274530903124001311573319970479546664310699385946445932433446228958967090577712847180076330092786157851104276122739833466320371842481319328275399242651596013778147395632513417102247557453503274398987833415502686348369683024389811718716699081397668250766446807682247484673901847762163043263890858046405786430142205924033099328211273010646601901241576905270202947411515204995929891371226921667971510450702016369459075789555276393532566701239645175919211074555997343671054060530109976472891015221925356822941857736147218658683225199233927135236756866679017761844737456541241263161529059466823309012347716029832892362086138624141717439696781927448882687725697212787128968455531459661002767739284615849997514055090824760935279607810415526525754409334571339621119738317266474186233678306286912485650490061371488015726985953587835609948928157234172927561363694509598628327490360054124339224411922264871084496709352013739407696629445523685457782953693921027039345026056642288904447438647677390650693601098690434002038839542681913392019098690000537361176181727674124710596459463403516716682810942234160362646865426952537270372856638533149880589218373887089430509704230687202521421908762988544010122890414667453329496683746031056113754996942611184566923493716381141819284492973461727241510490387697692409952545634291671630960272967230534953309208985752136487837445252869064116460985178799457841631290098633027553249225746288534808596165018056277359798020712404658537274149109259272822281594930622473791299072845939261564465484953930031080076069108237480701592930607068941286070387526674943193004332033240347977247220127013153232555085181596751773848805422216965681015624959325776783993779628388969668487049894605892600424794532757344557646625034795967685962152088026354013531015789750550597990330885887074285833699598921591220 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560330_0,cap_relativeHlawka320Band0BoxCap560330_1,cap_relativeHlawka320Band0BoxCap560330_2,cap_relativeHlawka320Band0BoxCap560330_3,cap_relativeHlawka320Band0BoxCap560330_4,cap_relativeHlawka320Band0BoxCap560330_5,cap_relativeHlawka320Band0BoxCap560330_6,cap_relativeHlawka320Band0BoxCap560330_7,cap_relativeHlawka320Band0BoxCap560330_8,cap_relativeHlawka320Band0BoxCap560330_9,cap_relativeHlawka320Band0BoxCap560330_10,cap_relativeHlawka320Band0BoxCap560330_11,cap_relativeHlawka320Band0BoxCap560330_12,cap_relativeHlawka320Band0BoxCap560330_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560330_0 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470901709747119260445676793552747310469749019590568027096587736966229049865256568526284388878409607828625850503557841914091549617038007605967041008124056000478282553206774212264541609547106589708377001050318129853031811388153094885885245570953345 (-10264019462108164803/2567500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_1 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470932940017841492316449181704653380061586779107458686085924258643673559748722108020335654125579695237844693240807042044945703863880106188965232632168273944649859391839077058180401962354974737956748720654131887066139363937020632513681067538460801 (-128301396449707144386267/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_2 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3471005402580937038032941047218514225751983940994909057557324311199170976314406801862380183495631973514747788764833524130194677494188219859386805326281382807949460051081072613345892184933888535787179373756984608594416149110137729308917177214447874 (-513216310673282294788329/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_3 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470757435794214318397064024009688035872776757772550644897528308714542345863371071172045957096269813095545609606712454438994447078288941740203453630551577248689274939380416787395704060515004698921299797633785588268212325965814440157159003497103491 (-513179639969316991514307/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_4 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470951537526846032462878983295765814065025490031720730982649131707659963248490876466378557076501086436876804467830052734223617624905759221296688693545025664027085798779760067943981610477629972080835707119421774704851754403409250936012404339126533 (-64151043625480161952179/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_5 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470784915306817905588776742417101975796496863364755895936917485701487365694624410359232742324622127844134845713804537846378606397314948985447237586955320058917539697939763453094204874034538114757783779201801836124790545834104316939560803002622083 (-513183698773793729076807/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_6 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470956799006984384313269500309026802405819980749420628063542186336028843568161854719669147813982903989777050010576779469084392686720174702230138708747108001347848323539228509241052122874277450495855622365752279215018970046831736417276584821928197 (-128302282698891143401233/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_7 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470839561768850318905103330904384115142737890244108658484442162414941171648179168270808121060983566746251310275212850730746107452609593252011224939580872501063856480055165357832989325987171465204540437594048578933473730956435627718155158226550915 (-256595890212356903845557/64187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_8 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3471042753880533220283651032129805046760479185594828084778508924245456807093235913572495102306357928149915978601785813256974888073494665664251103940640442297911222339373634965828135160990955392630030386492403452748329544188402703277870139715236101 (-41057745935400138807/10270000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_9 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3463948507462576649930998228249564823317234227709361452007668770754656335727888520839161375782908837123165253313854300117609980339898622602102669759528876201797162455477935176861236071187031901687657098083877839494288259513151500766492935940616449 (-40973831560665738597/10270000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_10 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3464613225151354817254221883809272067598749599912471738363582502412116458689790881624300500691042174646743399684407281707910672683342179538608562024800586982822620174273295121365660880783645419616169862339984716287119397927562644790461259688849665 (-128067792844768643532483/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_11 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470411089747675001982751093212058593444630135647905813600786500972396946068735417378649342970609336610070830185061366633144923475351152324485196704770390568048087142931890081944930574634410966023652809504335327094231391141105303974400767464927360 (-64141053418506890980017/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_12 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3463041449124253681489900811779882156647704938191005479736601712132991800292427170752494481601374613926067223884614081076290741623237728960572832250184218869197130751124982642875697411069558113309992874742310154555050609638327231479076995552014464 (-8192620323018450099/2054000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_13 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470393429928199994674436339361927046835896653838750986183974559031321037540155228509907143079692136266932007599100611691372774941936731620010499934699884506307831728011366411508599722166863101057899621837377892478410178941357327035927763674870026 (-128281454014666718669409/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_14 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470229698917555409834670917113664184949484536975849496149884674814603146753071588485764991778462965153259283558521381752271929671158253447215995418140791091822524486397633416238221656678424591360322517767336639452561759230037097006031658297995530 (-2052406473418984989936081/513500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_15 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3470042655903327059838294956770471565160030931548122134287794730686239181733026806694264398539074963482054391852378618189766268128308820277697461108600677366951413761284415284792371009509664820692805685553835137777835124847965588513112758840279170 (-128268487322514710626233/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_16 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3464473248942126552758372147718712379202077348435006513351152558714502770778394618448955279662049251400789639692337632987059342620734931318798191088925935009833660044264867208295250320337603627409343917069561208346293506052220057534005567470059650 (-40980037771915870893/10270000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_17 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3463602109322175062624122165887650693776727982908519230849783346825590530724697036378126601592241577259835691210855484309781248498206519700861325375242337381946224823050685955888118023977431280439863958117585738559239899602512610247359756835414146 (-64015208558664729866571/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560330_18 : ReplayLeaf 106 14 := (decodeReplayLeaf 16 3466172733073775350493456221844237963717222177395338757815327829778412519712560208646479452230264536501138668299998681741911263995266997173541847277778765847729714644071726335167669826367922894384642142427599920652006913207316568522012800536510594 (-16015679802872335135701/4011718750000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560330 : ChartTree 106 14 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560330_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560330_1))
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560330_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_4)))
                  (.split 2 true
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560330_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560330_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560330_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560330_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560330_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560330_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560330_14))
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560330_15)
          (.leaf leaf_relativeHlawka320Band0BoxCap560330_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560330_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560330_18))

private def supportIndex_relativeHlawka320Band0BoxCap560330 {n : ℕ} (start : ℕ) (h : start+n≤106)
    (j : Fin n) : Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560330_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560330.support (supportIndex_relativeHlawka320Band0BoxCap560330 0 (by decide) j)).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560330_through106 : ∀ j : Fin 42, ((model_relativeHlawka320Band0BoxCap560330.support (supportIndex_relativeHlawka320Band0BoxCap560330 64 (by decide) j)).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560330 : ∀ j, ((model_relativeHlawka320Band0BoxCap560330.support j).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560330 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560330_through64 a
    rwa [hEq] at hValid
  by_cases ht106 : j.val<106
  · let a : Fin 42 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560330 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560330_through106 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560330_0_valid : leaf_relativeHlawka320Band0BoxCap560330_0.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560330_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_1_valid : leaf_relativeHlawka320Band0BoxCap560330_1.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560330_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_2_valid : leaf_relativeHlawka320Band0BoxCap560330_2.Valid model_relativeHlawka320Band0BoxCap560330 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560330_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_3_valid : leaf_relativeHlawka320Band0BoxCap560330_3.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560330_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_4_valid : leaf_relativeHlawka320Band0BoxCap560330_4.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560330_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_5_valid : leaf_relativeHlawka320Band0BoxCap560330_5.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560330_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_6_valid : leaf_relativeHlawka320Band0BoxCap560330_6.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560330_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_7_valid : leaf_relativeHlawka320Band0BoxCap560330_7.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560330_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_8_valid : leaf_relativeHlawka320Band0BoxCap560330_8.Valid model_relativeHlawka320Band0BoxCap560330 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560330_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_9_valid : leaf_relativeHlawka320Band0BoxCap560330_9.Valid model_relativeHlawka320Band0BoxCap560330 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560330_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_10_valid : leaf_relativeHlawka320Band0BoxCap560330_10.Valid model_relativeHlawka320Band0BoxCap560330 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560330_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_11_valid : leaf_relativeHlawka320Band0BoxCap560330_11.Valid model_relativeHlawka320Band0BoxCap560330 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560330_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_12_valid : leaf_relativeHlawka320Band0BoxCap560330_12.Valid model_relativeHlawka320Band0BoxCap560330 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560330_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_13_valid : leaf_relativeHlawka320Band0BoxCap560330_13.Valid model_relativeHlawka320Band0BoxCap560330 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560330_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_14_valid : leaf_relativeHlawka320Band0BoxCap560330_14.Valid model_relativeHlawka320Band0BoxCap560330 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560330_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_15_valid : leaf_relativeHlawka320Band0BoxCap560330_15.Valid model_relativeHlawka320Band0BoxCap560330 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560330_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_16_valid : leaf_relativeHlawka320Band0BoxCap560330_16.Valid model_relativeHlawka320Band0BoxCap560330 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560330_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_17_valid : leaf_relativeHlawka320Band0BoxCap560330_17.Valid model_relativeHlawka320Band0BoxCap560330 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560330_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560330_18_valid : leaf_relativeHlawka320Band0BoxCap560330_18.Valid model_relativeHlawka320Band0BoxCap560330 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560330_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560330 : tree_relativeHlawka320Band0BoxCap560330.Valid model_relativeHlawka320Band0BoxCap560330 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560330_0_valid,leaf_relativeHlawka320Band0BoxCap560330_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560330_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560330_3_valid,leaf_relativeHlawka320Band0BoxCap560330_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560330_5_valid,leaf_relativeHlawka320Band0BoxCap560330_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560330_7_valid,leaf_relativeHlawka320Band0BoxCap560330_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560330_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560330_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560330_11_valid,leaf_relativeHlawka320Band0BoxCap560330_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560330_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560330_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560330_15_valid,leaf_relativeHlawka320Band0BoxCap560330_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560330_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560330_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560330 (p : ℝ) (hpa : (1027/320 : ℝ)≤p) (hpb : p≤(411/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (59889827/51350000 : ℝ) (147786453/64187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560330.orders model_relativeHlawka320Band0BoxCap560330.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560330,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560330.orders model_relativeHlawka320Band0BoxCap560330.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560330.orders model_relativeHlawka320Band0BoxCap560330.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560330.caps j).Valid (1027/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560330_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_13_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560330.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560330.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560330,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560330.signs i (model_relativeHlawka320Band0BoxCap560330.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560330 p (1027/320 : ℝ) (411/128:ℚ) (411/283:ℚ) supportGridRelative411d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative411d128n128,support_relativeHlawka320Band0BoxCap560330,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560330 valid_relativeHlawka320Band0BoxCap560330
private def model_relativeHlawka320Band0BoxCap560331 : ChartReplay 128 179 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative411d128n128 (by decide) (411/283:ℚ) 65790310847151723041817606708450081732733093452377597480793048859823208113935440668182175478329179763159731655639861814396817239174125105808546939768067172196953384669419443388313864517030797947319692463175359984225900470742632368900614797542830850707477617549753525696278301584979671277025328060937146617827101900212369340910040537963558016126874142930819526380434151489645220210957772345894066711607630285377876008380783650748060076887274866105261140303391480440837802767307474249824244510630111346720202221256813217475376731267847469880181524751424447437183515548216079784736326850531425082254695318302264958158073755113496261402531573594387382167001764647615986857269642338892780814470113989158353641027104217330058834673068831540391935399277197848516211070655718502969131745586583873797865482903953751479748728205136776921237265437836745721980345125105464679418828845484961083505035015321771169552275231585047643871192947406784453335363949800094017234863742078086888179654986780970616143001277727120141235526011940568219815432921523153251319220834051040821301777896638742987266438438918552706546157533297765158012735029969441787193617089248867720921919474860115694206795762412011835924881185095095497359846686661713839188729199974294257126340370312068752393684160702676069362276526928806396777329142735258894619399190700767740741209067563526884940338748106688363778798560638030922822418616303591086965805270592868264180040310632957870647317999950681437193335086817407418631853414418794729859526347506804233930206616535421000204546646109215182498998398218820453085407435646136594486588859250816635393887538474683124217162365537226404842264417511607770579396557296930852244692303438003189696582383612374287844699459913590072273385330412650602356108789358704217318624036693364044471077178595931934837823473672473596773553989951108921781254666234979268830484192707644623164961266026341520592516650346249429054804608282626657127582406259242177207312515897182244141293928031494670907658626753991552654763211438404676493119943689264800667387938641512960598092459661666341817400477939543464108546486136386514542539644179840190124524546400777488974501731239012017289630288637162582445426299670932846910738757069180342467831499513409396590247255613899186193203249343095366511534599861295098323737612650666980014751059495099317134476157101356243196973400192382498318863631137723253026850879371943347269110281989680240852610234594834516555413068429182406054045071823235393926419610885752981744294880435950284318203922814443604561195360674253015992138679759597024197056494355184034416927654236365698985346677928601377117677805803912658593551223229994922113274519066778559156332768083445333610288719023672989293967000570788500792684361276271600598874477585563751398623323677194622837158769127264652272455213973532666414458646984173838114912943366644982267102709700494124574077964999283467630267728032928296656959184333045978253032860795525424084650832789308213264292168966665010776990074458619109700947894440225448223916375032733925728051373075871947181230659089397825696258003732221475132584973463388903136338366655809919263444380237145725147731230432424335407903464086500745774703341408591277667126595120484083566317274413121750976477632168582965596057168420342770495868829172986496306797704155744073589129966348702298994237639886234495244043227703569871584397631290421400011127040022155969917773813193950439761528587345303381018375567331836418118153307287804331445582068958460637276292585000974509606870390869181118456554423212444058132342431329986564849090909265618513528761313604971295185525628498669813489843296771554116661183814019756651863307129043395182562565872041385351283371422420456068167225504123038600195212873241918003775053590840373975934577623428461482905880397739642256939000013403794821406956495192035512387913658390596169539974210787713190907979485110146526284412921601042203568443465126735296819276460172787810761004982528040626402297991465295966346266843378185264617169983220823957769863664516194788312496958143070251720344483712292944156317035017825251364650310192330263436459111076232148714972248710186134022067739856184706638849680718514621327205073065518271073953757540831475754504955641648182601847028201390261865850168617099293216030012551379833451664442312980528926019665659984841031592128838340453193346253378859612573577003399421782840358316907042700577747979614957362166748913508856867103178156375371179302254867972776255886307303947800246240449351913700475254756015374402624747308407340721398912906438688630548903863989847504657612164237517016440423107955300485687743937671627386675657721919191544615316899297 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560330_0,cap_relativeHlawka320Band0BoxCap560330_1,cap_relativeHlawka320Band0BoxCap560330_2,cap_relativeHlawka320Band0BoxCap560330_3,cap_relativeHlawka320Band0BoxCap560330_4,cap_relativeHlawka320Band0BoxCap560330_6,cap_relativeHlawka320Band0BoxCap560330_5,cap_relativeHlawka320Band0BoxCap560330_7,cap_relativeHlawka320Band0BoxCap560330_9,cap_relativeHlawka320Band0BoxCap560330_10,cap_relativeHlawka320Band0BoxCap560330_11,cap_relativeHlawka320Band0BoxCap560330_12,cap_relativeHlawka320Band0BoxCap560330_13,cap_relativeHlawka320Band0BoxCap560330_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560331_0 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470932054422174697652034646005597874629676522550289345054163720614180660404913038431900609407299082200434872809256262227087376067972563144381816606213095577241525677786951725561071039856412673868658879870738607631081988635647609484007607437774977 (-16037670519791522466951/4011718750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_1 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470866858952934653289428386559809497805024408739091395662713864689702455043406969453266263440088682248369160110519818095887504576368368967074576316658552135693541268648478152441691272895527043438204650418922678199549050563744427867839356735058049 (-513195827721237154551807/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_2 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470975240234400216798712896628167483663635498102972666434793173147979964050259185110433249984191715803059317979738551284792682268832807944199459880605755554528307775411784218956605922565764914462647131884077567908658868087331904473941194910892161 (-513211859344052243760693/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_3 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3471021317256008649015385338323567217088615207924110325050800791808796793733831104123353563680640180307814850445634371498067247639398458554401796995920397718775022680572000474018481306505214331704080655737160707957160455277102142941989648283873538 (-64152332797723152727179/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_4 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470797548068536988952016672382283365047416907120464906949790655445555042282868907964814295399309732744812664052716387638949890027460743943882897030925319996017972345789995037795835945400307636560986655280841571562630126216493714607903258929287299 (-513185570057520144098193/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_5 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470961018609867699587470627804986946866906420112306308821428728540812508054439763017219697607768738122279708335958492418738981677576078629920193786954557619055112772784026932618224692590325311031958140406127528996197466880741340908356809043357958 (-513209738571553943344239/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_6 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470869151082896434417891429267280669878759587328247922861946288261970407316514103143031650840240827363429508424730707863273594429309150901388779507494949536180367890335726504037690881865022999373659185667080293946943754803301636705298352094331011 (-513196153754091916893261/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_7 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3471036997508698889669986298652106689281056003364651536013479911832499733632588183194635507046568934778893781094824977208096616587631810196324085009677969859743140089809608309445534969599230930122732943984347631307838205849104169638509350515781894 (-1026441967501207201917393/256750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_8 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470704847039760744444721573716275228302955976219541733447529515612637793209736612458852795583447475817097894146183784667895191380064555248353728220899415390120987684530346492093614301956519884469075810616267579356095888979886367438372100407455875 (-513171867246849497114307/128375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_9 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470855476443922489759883239402100589178050237998120487001430342193723678457726096179217693388198156170093650038237677869215139156553072225060137519331729171584601280855959737977573816173619057934948693951241489867674230189942991227071827136741507 (-4105553083561155909/1027000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_10 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470747876570397847673494988309748530582833850572559766440697102016587227275328790379246882237745736147370759244602474313424023882590139179449132863426980280938295903292076518043574482714422922183319689213932877417256163653818944592866567507521667 (-1026356448338916226757529/256750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_11 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470827059241788158749475700598301788552042903549356202687947012098863239195108793950233133100043700573109718798862217117568150295552622824201032537795847084846457421124569184868796224037746359697719459179226715960942430965231526400863850484609286 (-1026379863215075889174699/256750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_12 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470935883321087781072283287303708178535817141108546391597318145206700873685494905410930612956999638220639391939068039959530825367945516768296344555594695770624217816535412192703221946363973198584362101369981488583436109343557823715622976420720902 (-1026412063824060750042471/256750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_13 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470869984584700250052421425866500679264030868117079784989401174055678703161878095859238561621036023971803560597438154243237847110140478790680768142451440731317728336757999051396008565141894151136035346306318131216939934273367383365645365347234054 (-1026392572731362868932529/256750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_14 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3466038982081147190495166019706257376803635620261738995061174562421548336089748366286830797316098389754657312256101709815957075085065893223025310209947352396313836878878538688469257383261850829737964916163587755930778358635627525023410644364701953 (-128120494645783918123767/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_15 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470108163935743719055396194694922170889984513089291237838664331965602731857168459431545800942455129148955508801648192717228175727554466805284544977746871014053571411225407286260821615393797579264746314045012003866478868852696428908832500893495553 (-64135455595705443820929/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_16 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3465655675438982069750812071715044733798149840737134821306354417796675115420630857743107780993526399120204271217786754249162682340094921417999247878134779364698301634392726424235209008025051505834642921068453796620202521056779992275108719659200769 (-128106324025218688900659/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_17 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470248635036667792631824925176106048114347996150173245738233030964151785442278784378149166959020817524213555162071396107077557399578328957644307637742861774654936540442280499971662425492947875158000525866070570773469246864159774385293553819496576 (-64138050708736193020929/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_18 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3469048496626474800318187504090452687560006378944120643710930961209188784539969056071481159474494971803661979606419277899868372699867803522326720157079169288685332884940108509754704336589999106843855722118852891769589646070314440378724770699423872 (-128231741592538281949341/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_19 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3467516676592108975414814667858453338701080001204722679850366522991610922402613114381991097611447622676763489089523135576628270135933293734974806999616779137513424643624545275939891186410070255925969431020823309764201217341255595203459802956157056 (-64087559206454573189679/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_20 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470384235361423307363471919684337610393806818318513569970264466529899124287326409122144312454240943372528946344736781190932963105876526476655823028199109448695582072060284686592753704405028497557392412566056044751259025906191302052189262005547265 (-64140557871147907517517/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_21 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470227849585427512642188926907802832625276244277201876770936944496606909949100405838421622403304044141362710449444538998553272767805442755228122149407445199502118934790358286021157900090983564629004017416117561389733900524760448353054957303640328 (-128275331952600804231909/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_22 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470309037870533952880422682366633987576814339557250869123033258943412217016278460345124812304027998429146718264566015178177620534075423626904573076876710591018963497755849993959512577032417666386808343825521166595748290749538744443297434586984713 (-2052453354178153538775537/513500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_23 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3470336282960755944342841683110056060621642978261163020650159973182399162381490703484644318387102197507318197431479633913805872928884106347146221203910334424587889004211595613547777732664452500113195088532422369958012426176547331317692644084068482 (-64139671504221255427179/16046875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_24 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3469099105814142708576512619849682005818611193775299972267847394632888593881353721384487741556245842050216807111034028665664291495159055735676530316755649329587502012555324812603919205878217006487998049243233947359094590308896600152073945443156098 (-128233610484252215398767/32093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_25 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3466972686430269840502650120263632821220047521613075327672378934179807642695519274528654512231084576386831430315717733905686964193580408450430554313296974553310965317026721217223937172211087336919334460952533465617862202288969783551348736313028738 (-10252400748806607441/2567500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560331_26 : ReplayLeaf 179 14 := (decodeReplayLeaf 16 3466128635618952290404237823219702605851501332410977421247363933473748185890158639449577685317186460663886830421224557558842395469217661365361801221411593781116551034152156910115163698676112156861977771555165245295274266380030750828728805766525058 (-2049980951172919965505809/513500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560331 : ChartTree 179 14 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560331_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560331_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560331_2)))
                (.split 2 false
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap560331_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560331_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560331_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560331_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560331_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560331_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560331_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560331_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560331_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560331_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560331_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560331_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560331_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560331_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560331_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560331_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560331_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560331_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560331_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560331_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560331_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560331_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560331_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560331_26))

private def supportIndex_relativeHlawka320Band0BoxCap560331 {n : ℕ} (start : ℕ) (h : start+n≤179)
    (j : Fin n) : Fin 179 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560331_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560331.support (supportIndex_relativeHlawka320Band0BoxCap560331 0 (by decide) j)).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560331_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560331.support (supportIndex_relativeHlawka320Band0BoxCap560331 64 (by decide) j)).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560331_through179 : ∀ j : Fin 51, ((model_relativeHlawka320Band0BoxCap560331.support (supportIndex_relativeHlawka320Band0BoxCap560331 128 (by decide) j)).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560331 : ∀ j, ((model_relativeHlawka320Band0BoxCap560331.support j).witness).Valid supportGridRelative411d128n128 (411/283:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560331 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560331_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560331 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560331_through128 a
    rwa [hEq] at hValid
  by_cases ht179 : j.val<179
  · let a : Fin 51 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560331 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560331_through179 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560331_0_valid : leaf_relativeHlawka320Band0BoxCap560331_0.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560331_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_1_valid : leaf_relativeHlawka320Band0BoxCap560331_1.Valid model_relativeHlawka320Band0BoxCap560331 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560331_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_2_valid : leaf_relativeHlawka320Band0BoxCap560331_2.Valid model_relativeHlawka320Band0BoxCap560331 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560331_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_3_valid : leaf_relativeHlawka320Band0BoxCap560331_3.Valid model_relativeHlawka320Band0BoxCap560331 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560331_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_4_valid : leaf_relativeHlawka320Band0BoxCap560331_4.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560331_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_5_valid : leaf_relativeHlawka320Band0BoxCap560331_5.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560331_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_6_valid : leaf_relativeHlawka320Band0BoxCap560331_6.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560331_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_7_valid : leaf_relativeHlawka320Band0BoxCap560331_7.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560331_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_8_valid : leaf_relativeHlawka320Band0BoxCap560331_8.Valid model_relativeHlawka320Band0BoxCap560331 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560331_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_9_valid : leaf_relativeHlawka320Band0BoxCap560331_9.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560331_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_10_valid : leaf_relativeHlawka320Band0BoxCap560331_10.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560331_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_11_valid : leaf_relativeHlawka320Band0BoxCap560331_11.Valid model_relativeHlawka320Band0BoxCap560331 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560331_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_12_valid : leaf_relativeHlawka320Band0BoxCap560331_12.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560331_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_13_valid : leaf_relativeHlawka320Band0BoxCap560331_13.Valid model_relativeHlawka320Band0BoxCap560331 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560331_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_14_valid : leaf_relativeHlawka320Band0BoxCap560331_14.Valid model_relativeHlawka320Band0BoxCap560331 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560331_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_15_valid : leaf_relativeHlawka320Band0BoxCap560331_15.Valid model_relativeHlawka320Band0BoxCap560331 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560331_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_16_valid : leaf_relativeHlawka320Band0BoxCap560331_16.Valid model_relativeHlawka320Band0BoxCap560331 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560331_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_17_valid : leaf_relativeHlawka320Band0BoxCap560331_17.Valid model_relativeHlawka320Band0BoxCap560331 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560331_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_18_valid : leaf_relativeHlawka320Band0BoxCap560331_18.Valid model_relativeHlawka320Band0BoxCap560331 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560331_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_19_valid : leaf_relativeHlawka320Band0BoxCap560331_19.Valid model_relativeHlawka320Band0BoxCap560331 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560331_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_20_valid : leaf_relativeHlawka320Band0BoxCap560331_20.Valid model_relativeHlawka320Band0BoxCap560331 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560331_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_21_valid : leaf_relativeHlawka320Band0BoxCap560331_21.Valid model_relativeHlawka320Band0BoxCap560331 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560331_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_22_valid : leaf_relativeHlawka320Band0BoxCap560331_22.Valid model_relativeHlawka320Band0BoxCap560331 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560331_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_23_valid : leaf_relativeHlawka320Band0BoxCap560331_23.Valid model_relativeHlawka320Band0BoxCap560331 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560331_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_24_valid : leaf_relativeHlawka320Band0BoxCap560331_24.Valid model_relativeHlawka320Band0BoxCap560331 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560331_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_25_valid : leaf_relativeHlawka320Band0BoxCap560331_25.Valid model_relativeHlawka320Band0BoxCap560331 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560331_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560331_26_valid : leaf_relativeHlawka320Band0BoxCap560331_26.Valid model_relativeHlawka320Band0BoxCap560331 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560331) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560331_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560331 : tree_relativeHlawka320Band0BoxCap560331.Valid model_relativeHlawka320Band0BoxCap560331 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560331_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560331_1_valid,leaf_relativeHlawka320Band0BoxCap560331_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560331_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560331_4_valid,leaf_relativeHlawka320Band0BoxCap560331_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560331_6_valid,leaf_relativeHlawka320Band0BoxCap560331_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560331_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560331_9_valid,leaf_relativeHlawka320Band0BoxCap560331_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560331_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560331_12_valid,leaf_relativeHlawka320Band0BoxCap560331_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560331_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560331_15_valid,leaf_relativeHlawka320Band0BoxCap560331_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560331_17_valid,leaf_relativeHlawka320Band0BoxCap560331_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560331_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560331_20_valid,leaf_relativeHlawka320Band0BoxCap560331_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560331_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560331_23_valid,leaf_relativeHlawka320Band0BoxCap560331_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560331_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560331_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560331 (p : ℝ) (hpa : (1027/320 : ℝ)≤p) (hpb : p≤(411/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (59889827/51350000 : ℝ) (147786453/64187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560331.orders model_relativeHlawka320Band0BoxCap560331.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560331,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560331.orders model_relativeHlawka320Band0BoxCap560331.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560331.orders model_relativeHlawka320Band0BoxCap560331.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560331.caps j).Valid (1027/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560330_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_13_valid
    · exact cap_relativeHlawka320Band0BoxCap560330_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560331.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560331.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560331,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560331.signs i (model_relativeHlawka320Band0BoxCap560331.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560331 p (1027/320 : ℝ) (411/128:ℚ) (411/283:ℚ) supportGridRelative411d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative411d128n128,support_relativeHlawka320Band0BoxCap560331,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560331 valid_relativeHlawka320Band0BoxCap560331
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1027/320 : ℝ)≤p) (hb : p≤(411/128 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (59889827/51350000 : ℝ) (147786453/64187500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560330 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560331 p ha hb X h he ht

#print axioms solution
