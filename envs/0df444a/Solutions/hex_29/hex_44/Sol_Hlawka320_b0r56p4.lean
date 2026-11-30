-- Prove2me | solution 1 for Hlawka320.b0r56p4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:59:01.956338+00:00
-- url     : https://prove2.me/submissions/2bb0054d-d64f-4b1d-b834-0803e5804156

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

def gridExponentsRelative513d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227873331420, 10227873331423), (10457341270365, 10457341270368), (10688390560660, 10688390560663),
  (10921008253234, 10921008253237), (11155181694578, 11155181694581), (11390898515796, 11390898515799), (11628146622218, 11628146622221),
  (11866914183528, 11866914183531), (12107189624383, 12107189624386), (12348961615491, 12348961615494), (12592219065114, 12592219065117),
  (12836951110977, 12836951110980), (13083147112552, 13083147112555), (13330796643705, 13330796643708), (13579889485673, 13579889485676),
  (13830415620358, 13830415620361), (14082365223923, 14082365223926), (14335728660662, 14335728660665), (14590496477143, 14590496477146),
  (14846659396601, 14846659396604), (15104208313561, 15104208313564), (15363134288699, 15363134288702), (15623428543902, 15623428543905),
  (15885082457539, 15885082457542), (16148087559919, 16148087559922), (16412435528933, 16412435528936), (16678118185868, 16678118185871),
  (16945127491380, 16945127491383), (17213455541628, 17213455541631), (17483094564554, 17483094564557), (17754036916305, 17754036916308),
  (18026275077785, 18026275077788), (18299801651339, 18299801651342), (18574609357556, 18574609357559), (18850691032190, 18850691032193),
  (19128039623188, 19128039623191), (19406648187829, 19406648187832), (19686509889959, 19686509889962), (19967617997325, 19967617997328),
  (20249965878999, 20249965879002), (20533547002891, 20533547002894), (20818354933349, 20818354933352), (21104383328835, 21104383328838),
  (21391625939677, 21391625939680), (21680076605905, 21680076605908), (21969729255145, 21969729255148), (22260577900588, 22260577900591),
  (22552616639025, 22552616639028), (22845839648938, 22845839648941), (23140241188658, 23140241188661), (23435815594578, 23435815594581),
  (23732557279417, 23732557279420), (24030460730547, 24030460730550), (24329520508359, 24329520508362), (24629731244685, 24629731244688),
  (24931087641271, 24931087641274), (25233584468283, 25233584468286), (25537216562871, 25537216562874), (25841978827761, 25841978827764),
  (26147866229902, 26147866229905), (26454873799140, 26454873799143), (26762996626934, 26762996626937), (27072229865111, 27072229865114),
  (27382568724651, 27382568724654)
]

def supportGridRelative513d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative513d160n64[i.val]!⟩

theorem supportGridValidRelative513d160n64 : supportGridRelative513d160n64.Valid (513/353:ℚ) (513/353:ℚ) := by
  decide +kernel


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
private def cap_relativeHlawka320Band0BoxCap560040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_0_valid : cap_relativeHlawka320Band0BoxCap560040_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_1_valid : cap_relativeHlawka320Band0BoxCap560040_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_2_valid : cap_relativeHlawka320Band0BoxCap560040_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_2) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17527/25000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_3_valid : cap_relativeHlawka320Band0BoxCap560040_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9982645712759/10000000000000:ℚ),(855173/50000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_4_valid : cap_relativeHlawka320Band0BoxCap560040_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_4) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996851311189/10000000000000:ℚ),(286949/50000000:ℚ),(80493/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_5_valid : cap_relativeHlawka320Band0BoxCap560040_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_5) (p:=(16/5:ℚ)) (caps:=![⟨(175277459/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(175277459/1250000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1243536661291/1250000000000:ℚ),(141699/4000000:ℚ),(80241/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_6_valid : cap_relativeHlawka320Band0BoxCap560040_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_6) (p:=(16/5:ℚ)) (caps:=![⟨(23581643793/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23581643793/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_7_valid : cap_relativeHlawka320Band0BoxCap560040_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_8_valid : cap_relativeHlawka320Band0BoxCap560040_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_9_valid : cap_relativeHlawka320Band0BoxCap560040_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_10_valid : cap_relativeHlawka320Band0BoxCap560040_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_10) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_11_valid : cap_relativeHlawka320Band0BoxCap560040_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_11) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560040_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560040_12_valid : cap_relativeHlawka320Band0BoxCap560040_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560040_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560040 : ChartReplay 64 132 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 1115813466215096794984338871073499590297578586262320773920655668018297477740008557255320391166936637406812882541332544099172564242978040259878714591620788035072151985546754438890821785149096183219466909686689822691168539781005804897270855601458786792720092556199967141692450358610226165851572644322379589353150218483652933678924239578353660124832071848905613443805853366370472171794184576008405746120791158020743032876572248905684188893224893678726649435519722209704759472870303990850729997792019566451649295774179166084130797755371279133778804982073708046453701305818025709479953695605032112375221808925139257945441554707660995477868444908946218644489046805166339343274721920837704454006281375091852593156588091795797020623463397847054275981623115870050582651945731516522861063032117413634489724807269385240878499343977614116719017730732722303229528997170754658539899599857057448829784325784952889073186001060570001223912054385222739180495298522883328234042534300419478799615842565126750829434505153149853852966034889687064216098172112758450066318469667511237253042673158680067493826457571526700417032080671951785074564147842547931644706516990987077336074014085094729694506706561719737262700914628208597930675105544666024063473637983332015059422067104930763232339726377330017244909857017135453866669193074423832014010099257016745304659720539274426936299409344381165383560740120316114327684903627744042138217813971341919186701293338420589570851449185912487656436744469929415286760396237649018412540930973045499167193769451409285883887182598862444544256291690127966854559924060198847585538861773730716933218257628001186369577912572793156457901654451043662982656791203596072257000056764051636837144061541931296975208782630415792040787522977794983210025427008387515827176410551252338269853134452290325860706119923322773115743302323650068316584774805289548822086743026858706718607828501106394183921804357429974491792226545263340947871026029508495186857656981174459365347339234826959451527440232841658058055716410662025928151680458127797295115992905233651288503576157358294665546604546170609327165088176174779058302220629867514905161282789546599633886628903598420574133367852923205026841352943272950521860560252826359982806583119539155703307873461949347058747444555495973413067546615637449881474816470871229752125229256056428165344940011375469266747203351049237801163646913142187605436882250040898853683867396971188688186485319542856713410282493618970793252341541368075543096677355801159372526595649715359416424744408572330829533848664665846497402837626064650352486333804626802327150378562951782928013964329410543215472552226329337103844432851344280136060330323731300739511243687651445628611683397027874580633610075371598089964958214703048384423429960097883524359871706175797179947632612749217962422369190029537530971416730682556908624899532190589835174536063290339789503749106119254499556063335287546947393960030030420244224578815664415218774421493127322259119064478193180694774267007025923788740940142772359830026098732402034860851001316705664384848715904637728316449313151659463733469981519529749702042560633231711333932068475447933630154793038342690440369252218514266585295174157786203619709136062630356403254363555654425564877818904997656278734635179419285665013668544594681595805373982088907016022081566189406703888114623043203274043945047517429300530051105811901270455285188228161512927509977533370707452427144199011 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560040_0,cap_relativeHlawka320Band0BoxCap560040_1,cap_relativeHlawka320Band0BoxCap560040_2,cap_relativeHlawka320Band0BoxCap560040_3,cap_relativeHlawka320Band0BoxCap560040_4,cap_relativeHlawka320Band0BoxCap560040_5,cap_relativeHlawka320Band0BoxCap560040_6,cap_relativeHlawka320Band0BoxCap560040_7,cap_relativeHlawka320Band0BoxCap560040_8,cap_relativeHlawka320Band0BoxCap560040_9,cap_relativeHlawka320Band0BoxCap560040_10,cap_relativeHlawka320Band0BoxCap560040_11,cap_relativeHlawka320Band0BoxCap560040_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560040_0 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453620873124095363423701781854544805614117996533034919543803400750350149853498892163280970515238361305676408744050106387990378435768429342247573658196511639737990142324265949711402782012048354685869671622157765720868121650598494231130222271070464 (-31076306345325129/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_1 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453143224496477241864190361216616353572006005675648081867185643782658003375099365339404308022011907094427781936276432089385224139282927481622151917057147323079610150377531936050877243958838312642629455779157084668444927629063503546280496241246464 (-19886085064287381/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_2 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3451954963486992740579441723603865215409754374743475414806027557112765745033369190698822675787360808447474489559699218176245340868079264489985118295342258881481985500533783646451823581885669492485070716162066274182743004551383433087075839761907969 (-49698105093478889/12500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_3 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453903690705002115773154256268649949979242664044933962558417681574563240876298233557544074680641778250966843248228492346290347916083355336051736137563994475773476603126317491053083818854636852897344711924260008247624020675670064937954013918986499 (-9945232265688111/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_4 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453902388358433366368657957931008570218029640022840817511299477263780541584619867077614302991874758218932927370295107100693618793644378249075160615423373799905881983099167520079368047733821753452499404662799859588281373070340836657705815254958341 (-994522845908040967/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_5 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3451863174100815703981811389373219685371785569266988719424996780887820432713062640110395566535234455104161268869164890882446623674269575595598982358222358040383896433327186174038198463883004095646654281204345276490728202096260474702560027631878401 (-198787132816931637/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_6 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3449934971864732358328603231715423056628485114770463098436695288407644398494604345342553660385050180406241357868882065197833757990821231227800468512383726202334914160103458348921107816438444550393764013593093299619418834357822537635333194137120896 (-993380477267991381/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_7 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453879493105751979492775366408260534398993776344048450267651986990387318156004804310024896106559202815042241269980943705098667543163442386832179943109089303742177302665583887248131027596550218400016672867672224449208888372295953458977043810812163 (-39780650770053357/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_8 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453890667239313063697941741232938268257286355654950478446017267224655065410036182423846009022033119311681480676764234319200770844228796981124328420730575900587939527110960621312493689274386588192392003071482084114021868966238513538466424099111173 (-248629872206589473/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_9 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452727671753265913677157904806011004713121910146281556919950673369165816595640892418271457476840480212845630131555066324299488464875092091428074616222453182320095336150526047525608685456569967646494884652503211610189539361972850875323243081433345 (-994184601642196423/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_10 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452392577981082328932851494255366603055199086076865499610182151009606404074131574372829645586260772760296202505978445842709149065834989432391415489764673446104573302857038748842715664528575223747366103892752625180264715383263673707574843767718145 (-994088112780462503/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_11 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3450459739391214065312552699145630127840628799796308862765321779091062085122861992508621114719662949043485680447050045304557930439307977702260727919714807196360981482689719491556345047236556702607798500067291519908524523043614427532046595400814720 (-2483828925561741/625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_12 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453830290452377939463446273603720003024637826141822802223913124011948063744494148787896728922543836557509962888979978983064613126015404834317661188848550599218784525242204139252460943116577588673780023893615210428257004797599884232629637755281538 (-994502091738051691/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_13 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452447380724702044901739817844401557017829208950180868297019711171004242359704807110213927001235615428182687604365668853079624159859508261814769880434072029512471224582305297191818073803849397868321092128925033556393809607867518065618832853762312 (-994103891136682459/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_14 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452966053269240838596623765592185824962726871626729644195028898551184377968185426494297225457418319736964456458672479831078108678590228696873005128573226466380314902334890909724608322128471065955217506898439625316550965466164742164796598163013896 (-497126628396846027/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_15 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453096678630104217593938863208945332924098442443435957966371662010320748247752322226731061377029175209207690208298845657418901703384885653045852082197806290461533707174183324817632101955281115456346595903713803575256591926147345254264424148697352 (-994290856157117837/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_16 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3452637835886941590293457679025985315234664304984950117416806120913320801624532219250005047505870108642263477610099853430261191505773814614998345476719988394169543549765985458784951569579223499012401869557511062912090458753459151766767532445433984 (-62134921609532543/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_17 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453435523160406317411983310257884548616782661702915820786277704706375613027777879382414501737035045785811599787202878373208781648368278684769340878464517575748697315465670914158867427894629088138675785732297524110178992422293384377820048719020300 (-15537318901202421/3906250000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_18 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453471676301159154106125099048264235271143180328309874963050832527242175339606012790449627395600684025318943644779022654258871316945096109463610561573902030302762024092954867311730278408600725614790665517863864929513916606741841773269876753498369 (-19887976602052503/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_19 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3449228839555063315791432606407362766019952637372208288643657411164152654177659057699960331603223413551854397909675257661042639722300254043570141602415917537606063889189406189770293124082128509866444747103445780287908295379230380491168641220141186 (-9931771338857343/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_20 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453260253359160847233804781365149515330981918204298713139582231305036145359570084305594592150433499667150668713392116560019847196004643805339763814596840608145304600012501590557110029389817030695420706974163184905734441759801908493331806884135176 (-198867587847824853/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560040_21 : ReplayLeaf 132 13 := (decodeReplayLeaf 16 3453558021878678974912074119648794560456216322335883582525345077271177481414799713903139589902297219965597541435079698661419037639992348336169625310820345979373770543954245224674592288363204906299169019808835085194788270660398236227728055593631872 (-994423681511819277/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560040 : ChartTree 132 13 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_0)
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_1))
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560040_2)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560040_3)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560040_4)))
                (.leaf leaf_relativeHlawka320Band0BoxCap560040_5))
              (.leaf leaf_relativeHlawka320Band0BoxCap560040_6))
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560040_7)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560040_8))
                  (.leaf leaf_relativeHlawka320Band0BoxCap560040_9))
                (.leaf leaf_relativeHlawka320Band0BoxCap560040_10))
              (.leaf leaf_relativeHlawka320Band0BoxCap560040_11))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560040_12))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560040_13)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_14)
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_15)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560040_16)))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560040_17)
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_18)
            (.leaf leaf_relativeHlawka320Band0BoxCap560040_19))
          (.leaf leaf_relativeHlawka320Band0BoxCap560040_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap560040_21)))

private def supportIndex_relativeHlawka320Band0BoxCap560040 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560040_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560040.support (supportIndex_relativeHlawka320Band0BoxCap560040 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560040_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560040.support (supportIndex_relativeHlawka320Band0BoxCap560040 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560040_through132 : ∀ j : Fin 4, ((model_relativeHlawka320Band0BoxCap560040.support (supportIndex_relativeHlawka320Band0BoxCap560040 128 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560040 : ∀ j, ((model_relativeHlawka320Band0BoxCap560040.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560040_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560040_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560040 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560040_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560040_0_valid : leaf_relativeHlawka320Band0BoxCap560040_0.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560040_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_1_valid : leaf_relativeHlawka320Band0BoxCap560040_1.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560040_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_2_valid : leaf_relativeHlawka320Band0BoxCap560040_2.Valid model_relativeHlawka320Band0BoxCap560040 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560040_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_3_valid : leaf_relativeHlawka320Band0BoxCap560040_3.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560040_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_4_valid : leaf_relativeHlawka320Band0BoxCap560040_4.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_5_valid : leaf_relativeHlawka320Band0BoxCap560040_5.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560040_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_6_valid : leaf_relativeHlawka320Band0BoxCap560040_6.Valid model_relativeHlawka320Band0BoxCap560040 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_7_valid : leaf_relativeHlawka320Band0BoxCap560040_7.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560040_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_8_valid : leaf_relativeHlawka320Band0BoxCap560040_8.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_9_valid : leaf_relativeHlawka320Band0BoxCap560040_9.Valid model_relativeHlawka320Band0BoxCap560040 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560040_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_10_valid : leaf_relativeHlawka320Band0BoxCap560040_10.Valid model_relativeHlawka320Band0BoxCap560040 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560040_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_11_valid : leaf_relativeHlawka320Band0BoxCap560040_11.Valid model_relativeHlawka320Band0BoxCap560040 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_12_valid : leaf_relativeHlawka320Band0BoxCap560040_12.Valid model_relativeHlawka320Band0BoxCap560040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560040_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_13_valid : leaf_relativeHlawka320Band0BoxCap560040_13.Valid model_relativeHlawka320Band0BoxCap560040 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560040_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_14_valid : leaf_relativeHlawka320Band0BoxCap560040_14.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560040_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_15_valid : leaf_relativeHlawka320Band0BoxCap560040_15.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560040_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_16_valid : leaf_relativeHlawka320Band0BoxCap560040_16.Valid model_relativeHlawka320Band0BoxCap560040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_17_valid : leaf_relativeHlawka320Band0BoxCap560040_17.Valid model_relativeHlawka320Band0BoxCap560040 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560040_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_18_valid : leaf_relativeHlawka320Band0BoxCap560040_18.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560040_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_19_valid : leaf_relativeHlawka320Band0BoxCap560040_19.Valid model_relativeHlawka320Band0BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560040_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_20_valid : leaf_relativeHlawka320Band0BoxCap560040_20.Valid model_relativeHlawka320Band0BoxCap560040 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560040_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560040_21_valid : leaf_relativeHlawka320Band0BoxCap560040_21.Valid model_relativeHlawka320Band0BoxCap560040 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560040_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560040 : tree_relativeHlawka320Band0BoxCap560040.Valid model_relativeHlawka320Band0BoxCap560040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560040_0_valid,leaf_relativeHlawka320Band0BoxCap560040_1_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560040_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560040_3_valid,leaf_relativeHlawka320Band0BoxCap560040_4_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560040_5_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560040_7_valid,leaf_relativeHlawka320Band0BoxCap560040_8_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_11_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560040_12_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560040_13_valid,⟨leaf_relativeHlawka320Band0BoxCap560040_14_valid,leaf_relativeHlawka320Band0BoxCap560040_15_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560040_16_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560040_17_valid,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560040_18_valid,leaf_relativeHlawka320Band0BoxCap560040_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_20_valid⟩,leaf_relativeHlawka320Band0BoxCap560040_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560040 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560040.orders model_relativeHlawka320Band0BoxCap560040.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560040.orders model_relativeHlawka320Band0BoxCap560040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560040.orders model_relativeHlawka320Band0BoxCap560040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560040.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560040_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_12_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560040.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560040.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560040.signs i (model_relativeHlawka320Band0BoxCap560040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560040 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560040 valid_relativeHlawka320Band0BoxCap560040
private def model_relativeHlawka320Band0BoxCap560041 : ChartReplay 64 150 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 11369243149337499553898779796215955402961147675100495276409663499791853726661647412915829785844119196720197550960851131564902775556315004699740393771369381225766701819646149379167716808228349488307805189027539400149367232430924172777575758719552767886590565360225901824867916211627394150931191157825477407488683045255478138865792771938407306886344133001309391597988539976742484682569945535802390134390265971496639361099518066917609610726588795923275278124358640007414446969421554241302257172156946007681707987801364035677918799314902094762938379760673216554465518682065029222985783167569826333535495369473030223663501590509419325174724864832652643027115930660435436950702522233563733097654593842413595416480458542416986589633294019258076847387360461577725287542246631476992026596148448868338659811334532048630486674432118383114787640086554449111355454487395847156657228921692877954138235062425619538176009784271945014762877259425126087759486792192591654053972877822173515974984810790737299817885578934839305148201391177601454488441986530862931014922635418967057720377541197670024776651877703458120315253493080762155994973359564216519657741263145160627673513081298316059022150041497261393605058349484925669805991090502301120928870831977443651567453219158616724195886890052907471824853143013598889687858036852823133232952152658775066589894729661613760061331657152433560362610887672960590087564643883121129868198159261515978384282993369034789141435701403940085224032280956841388039248967214666650031932305647045707671398478168102204506124356530971641195310048732049133319121967364525666940217180944816588172383011474138322492978418407028272003752812948246160909667185832010489842940230830787736713618401857070154770521312964930001106466428182010785223351000112781630548991306104442398184530852546367991235919370057354544894791499481740714209413779957142526308264130716068443242071476523333246227917045545987468638090137244089289284307090144650501661607741756260429022728856642429260614793934480349734459341897611040995932497514681509825810032483671711980004168492774334000001541780224739181282486148814650699547873017678460900281679122201330787311406511649618280815337875169978529231045075611840147651647611606624423942608277581167089322587805172445458918157399341879079931026102009997229384348892598506038392504996321543880691528668497629233761608792657055414464567760760358023727902547400352243159220675908594525245155393678195489297987893476016055449565387250859701342226656988079518511804794518894106356302573181351595459524251074739586285558171270183669730146206442057702582126054899992113572678330145797515549864742363753009472003832194255427287040730173949725275917008462550515650029498811793544732004978764047084116983426857100517557423878306848403683168683162133917636679037116299068717945664907366664141724952139716659004320894217501198409462441792446154403334858997102523937491306850728277088737398352369033432076580396159935925056983249750835536176989419637362736685146941918451088827687565044991657398152185814071275823526459810937206592160584019681614256965264797741581084784174445884227719723372447847060239081440585878525397986108462828640666777497802104569047602763971249025789379662618127682414554975816318627879818907318490208917797189809792852273095142003086171088876870293203257531903413227680008563446998863626589541337318704040562381805984358533838177429985336162536136851749387152143283978382090137341036929886738057026072285001663135711613152412372915538332667197210110210318212667703474230784682584109678461184536184283788008126533882330065715134745953733637449065288900554581472060100679575117415757427344515674960692860204866832167303661188935645761598049216328497024472712896751661013318065864238369467678040289952462495817385809456824986015489053730862459685583975714102530545828770052517920048666096708773365374819069056470381244325938182027301830017436907 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560040_1,cap_relativeHlawka320Band0BoxCap560040_9,cap_relativeHlawka320Band0BoxCap560040_2,cap_relativeHlawka320Band0BoxCap560040_10,cap_relativeHlawka320Band0BoxCap560040_12,cap_relativeHlawka320Band0BoxCap560040_0,cap_relativeHlawka320Band0BoxCap560040_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560041_0 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452458632999057640518414820836782435397031224942313021986732085823886929820274338018680065427826652568314546563766945925237235088096580387350905608808336503757516625045709703422284727283625033233445923643129416077186258760448316362793595769127168 (-497053567169065311/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_1 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452200924659999760040283248300710743147948252860216638386576528406935103440896192671989798279690733969317266174097522667133615963424901067406627177976304478053840209866681726031511213507753694738848806200766362185268875228257926632016461666525314 (-497016469041985467/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_2 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452116193992225664250393559207672427867897038526867692200233851770801683438205830090544335954226577059755146245827666330009750399195112951636848816603069003562915265461269219092788329465449175818724742565913711099966139625629317110809714309660928 (-248502132005295207/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_3 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3451971841898526523192494221293819202766114450733107050091623338393360754195067522906333601157345371790005509064321454994588076330215646258672503851482246682363607652587146898292065777022039779823362964060174456887079126088406240811674513385726081 (-993966965592699141/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_4 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452224418992102614452684776080823848093218312444683700427914262456271701658167702542977463091255092311832773017504835170499052936272229110206807319731792528396711061369834797112396964359541528309769268922589033525303654869011697712239699387154688 (-497019846974170611/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_5 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452075847295520514935078010549469251647891566013896611739086799941515258513999050767199703289280524927004739887995725818890977115873874249680628997960386791883877410416594934298306562516771404118472795526123015109503762443594343385119025097130113 (-993996899456370813/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_6 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3451963038035720552771257855754951635014999362392185213943390440471481946316989995922839472500052246991078580041148054474298325847297293791030248911866257364195209853942739207765404561577521029322472390977674951576960606405753263565444046176059648 (-993964423536286863/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_7 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3451885860978045801178399093677910139144783996595402095475376241984181681049869788627974660699765688853562058319121916766130382675564831872135122375455761017392952024277580258591379269654161430055554190237448579376963047328201542148618328652566657 (-62121388038902499/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_8 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452213557421718011124553522001282014045835775785698173052083997206143625980685936308144128613357779182350952390375358300100735500970860026811420124739427749561308523909350115344885612522027330714560259097716823629183365309181678361344796339564672 (-24850913932589901/6250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_9 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452020966411106236409107132202292940691841303567742741455979321890150846619981989190048270315724754268929978534053077590995249832647100030189223036785956943978631552368354599549703840655140057177323836493010699995648214241183719549491777614000256 (-248495283267778899/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_10 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452106452439890414675566561452254329032117977866281406511282222123950155486134773741492752579857526111097042484561433764343814748366400213949324093319930802717181364403930220556923269174518282612786054223539761670363813615814350714429160104734848 (-497002862223450867/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_11 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3451934386411204174639916263619374139185700404967431859014902926548856758538226203273985668986425531241182498096430666032861407400260368205427511075114223361429606215350501727746723070436204183909682242169004840283961176296122721004143167303438464 (-496978085386297509/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_12 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452275080273633791151810766042594467171278741756943529954623869932153686353935334012041212859582130453042132661049098793470576042703041452847591943897347820983473327957650316281794148268463001036652623106631895730154499170301376814723301414469891 (-248513572373535093/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_13 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452263880093141271232555401678927696811325393639623057644548985798886793985826816604471325712778309361149444263515344617094436693561090933539909782632018327340576386498762882837229045099949600601231738959363429906542135034018658093694246795804931 (-4970255271571671/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_14 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452139245526495859180187134737347964725190650125162554149484030665461333792097059710720165779208450791958523547830372704737041949958976585320955156908466538501913040596396241154863420690759993966659805425342616322147752041378959036143924039844099 (-62125948318504869/15625000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_15 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452192381266507295924366537676697977877846000605280098737395945388340056466835858415513150939472065446376510006630262452437634076131340377937117716293915105520733936989879515193187821870294662181984835209183834206092731237252959819042584749867267 (-39761218854975723/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_16 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3450372638452684259262428357946375255302468940557283097981834353137996644519687515237381003884890425255927241167826273384229352134722554079418582524322475834073963904363800099877447841843559988863829822515053310866687834460922947094549719474176260 (-248376625457592939/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_17 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3453722195687157217058434900758162176565209058294278338843345329137943785791878571599083956730249254178487608373883302044940226795011402250298687404132533214319963837565776851976956393150009197781349142085908396792935261266699900742706770340151427 (-198894191995734087/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_18 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3451474345509198042344228929651979428704874478615424420468209813664085698571723916626328585357134319485671858313945004979740022676812132377141507869127971207323657694817187795454216704755708253418594414074928050151618746930753164917139633608712321 (-496911860159419341/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_19 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3452032140544667687896435099575992175128051280506375815330931330374447203450803751257035510762126993570593834711561283779175945513705863605859126301780779262237725955924423380354976877160102258473559779078014921980315839710876338228819813655576835 (-248496081712781433/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560041_20 : ReplayLeaf 150 7 := (decodeReplayLeaf 16 3446174472193901905590804162633738444172299490578562840500142757665473924806613261755122497249648513903737215000037647168991678971249863106914280422732985972063691892963401273917462391681278251869088602675490093728952444515186932678217884110618884 (-992297675346719787/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560041 : ChartTree 150 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_3)))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_5))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_7))))
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_11)))
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_13))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560041_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560041_16))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560041_17)
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560041_18)
          (.leaf leaf_relativeHlawka320Band0BoxCap560041_19)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560041_20))

private def supportIndex_relativeHlawka320Band0BoxCap560041 {n : ℕ} (start : ℕ) (h : start+n≤150)
    (j : Fin n) : Fin 150 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560041_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560041.support (supportIndex_relativeHlawka320Band0BoxCap560041 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560041_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560041.support (supportIndex_relativeHlawka320Band0BoxCap560041 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560041_through150 : ∀ j : Fin 22, ((model_relativeHlawka320Band0BoxCap560041.support (supportIndex_relativeHlawka320Band0BoxCap560041 128 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560041 : ∀ j, ((model_relativeHlawka320Band0BoxCap560041.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560041_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560041_through128 a
    rwa [hEq] at hValid
  by_cases ht150 : j.val<150
  · let a : Fin 22 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560041 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560041_through150 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560041_0_valid : leaf_relativeHlawka320Band0BoxCap560041_0.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560041_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_1_valid : leaf_relativeHlawka320Band0BoxCap560041_1.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560041_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_2_valid : leaf_relativeHlawka320Band0BoxCap560041_2.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560041_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_3_valid : leaf_relativeHlawka320Band0BoxCap560041_3.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560041_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_4_valid : leaf_relativeHlawka320Band0BoxCap560041_4.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560041_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_5_valid : leaf_relativeHlawka320Band0BoxCap560041_5.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560041_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_6_valid : leaf_relativeHlawka320Band0BoxCap560041_6.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560041_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_7_valid : leaf_relativeHlawka320Band0BoxCap560041_7.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560041_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_8_valid : leaf_relativeHlawka320Band0BoxCap560041_8.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560041_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_9_valid : leaf_relativeHlawka320Band0BoxCap560041_9.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560041_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_10_valid : leaf_relativeHlawka320Band0BoxCap560041_10.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560041_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_11_valid : leaf_relativeHlawka320Band0BoxCap560041_11.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560041_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_12_valid : leaf_relativeHlawka320Band0BoxCap560041_12.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560041_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_13_valid : leaf_relativeHlawka320Band0BoxCap560041_13.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560041_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_14_valid : leaf_relativeHlawka320Band0BoxCap560041_14.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560041_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_15_valid : leaf_relativeHlawka320Band0BoxCap560041_15.Valid model_relativeHlawka320Band0BoxCap560041 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560041_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_16_valid : leaf_relativeHlawka320Band0BoxCap560041_16.Valid model_relativeHlawka320Band0BoxCap560041 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560041_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_17_valid : leaf_relativeHlawka320Band0BoxCap560041_17.Valid model_relativeHlawka320Band0BoxCap560041 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560041_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_18_valid : leaf_relativeHlawka320Band0BoxCap560041_18.Valid model_relativeHlawka320Band0BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560041_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_19_valid : leaf_relativeHlawka320Band0BoxCap560041_19.Valid model_relativeHlawka320Band0BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560041_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560041_20_valid : leaf_relativeHlawka320Band0BoxCap560041_20.Valid model_relativeHlawka320Band0BoxCap560041 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560041_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560041 : tree_relativeHlawka320Band0BoxCap560041.Valid model_relativeHlawka320Band0BoxCap560041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560041_0_valid,leaf_relativeHlawka320Band0BoxCap560041_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560041_2_valid,leaf_relativeHlawka320Band0BoxCap560041_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560041_4_valid,leaf_relativeHlawka320Band0BoxCap560041_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560041_6_valid,leaf_relativeHlawka320Band0BoxCap560041_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560041_8_valid,leaf_relativeHlawka320Band0BoxCap560041_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560041_10_valid,leaf_relativeHlawka320Band0BoxCap560041_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560041_12_valid,leaf_relativeHlawka320Band0BoxCap560041_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560041_14_valid,leaf_relativeHlawka320Band0BoxCap560041_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560041_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560041_17_valid,⟨leaf_relativeHlawka320Band0BoxCap560041_18_valid,leaf_relativeHlawka320Band0BoxCap560041_19_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560041_20_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560041 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560041.orders model_relativeHlawka320Band0BoxCap560041.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560041.orders model_relativeHlawka320Band0BoxCap560041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560041.orders model_relativeHlawka320Band0BoxCap560041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560041.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560040_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560040_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560041.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560041.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560041.signs i (model_relativeHlawka320Band0BoxCap560041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560041 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560041 valid_relativeHlawka320Band0BoxCap560041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(513/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560041 p ha hb X h he ht

#print axioms solution
