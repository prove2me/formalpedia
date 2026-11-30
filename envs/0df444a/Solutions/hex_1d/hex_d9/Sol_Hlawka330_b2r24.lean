-- Prove2me | solution 1 for Hlawka330.b2r24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:34:09.655146+00:00
-- url     : https://prove2.me/submissions/c88ed155-112e-4c64-bc8e-8b9bedb36eec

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

def gridExponentsRelative547d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221560655464, 10221560655467), (10444535097487, 10444535097490), (10668910720879, 10668910720882),
  (10894675219901, 10894675219904), (11121816576839, 11121816576842), (11350323051171, 11350323051174), (11580183169294, 11580183169297),
  (11811385714768, 11811385714771), (12043919719051, 12043919719054), (12277774452691, 12277774452694), (12512939416940, 12512939416943),
  (12749404335780, 12749404335783), (12987159148316, 12987159148319), (13226194001533, 13226194001536), (13466499243380, 13466499243383),
  (13708065416175, 13708065416178), (13950883250304, 13950883250307), (14194943658195, 14194943658198), (14440237728566, 14440237728569),
  (14686756720913, 14686756720916), (14934492060241, 14934492060244), (15183435332011, 15183435332014), (15433578277306, 15433578277309),
  (15684912788189, 15684912788192), (15937430903258, 15937430903261), (16191124803374, 16191124803377), (16445986807563, 16445986807566),
  (16702009369084, 16702009369087), (16959185071638, 16959185071641), (17217506625740, 17217506625743), (17476966865217, 17476966865220),
  (17737558743841, 17737558743844), (17999275332097, 17999275332100), (18262109814058, 18262109814061), (18526055484382, 18526055484385),
  (18791105745416, 18791105745419), (19057254104408, 19057254104411), (19324494170809, 19324494170812), (19592819653681, 19592819653684),
  (19862224359188, 19862224359191), (20132702188176, 20132702188179), (20404247133835, 20404247133838), (20676853279445, 20676853279448),
  (20950514796189, 20950514796192), (21225225941046, 21225225941049), (21500981054753, 21500981054756), (21777774559826, 21777774559829),
  (22055600958657, 22055600958660), (22334454831662, 22334454831665), (22614330835491, 22614330835494), (22895223701300, 22895223701303),
  (23177128233067, 23177128233070), (23460039305966, 23460039305969), (23743951864793, 23743951864796), (24028860922434, 24028860922437),
  (24314761558386, 24314761558389), (24601648917313, 24601648917316), (24889518207657, 24889518207660), (25178364700278, 25178364700281),
  (25468183727143, 25468183727146), (25758970680047, 25758970680050), (26050721009373, 26050721009376), (26343430222890, 26343430222893),
  (26637093884577, 26637093884580)
]

def supportGridRelative547d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative547d160n64[i.val]!⟩

theorem supportGridValidRelative547d160n64 : supportGridRelative547d160n64.Valid (547/387:ℚ) (547/387:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0240_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_0_valid : cap_relativeHlawka330Band2Box0240_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_1_valid : cap_relativeHlawka330Band2Box0240_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_2_valid : cap_relativeHlawka330Band2Box0240_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_2) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_3_valid : cap_relativeHlawka330Band2Box0240_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_4_valid : cap_relativeHlawka330Band2Box0240_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_5_valid : cap_relativeHlawka330Band2Box0240_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_5) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989543602151/5000000000000:ℚ),(373431/20000000:ℚ),(9113/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_6_valid : cap_relativeHlawka330Band2Box0240_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_6) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(777930071/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(777930071/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4993967489737/5000000000000:ℚ),(1159333/100000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_7_valid : cap_relativeHlawka330Band2Box0240_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_7) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(6609168687/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6609168687/2000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4988559452151/5000000000000:ℚ),(1867053/100000000:ℚ),(10987/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_8_valid : cap_relativeHlawka330Band2Box0240_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_8) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(777930071/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(777930071/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1992278335293/2000000000000:ℚ),(20117/781250:ℚ),(193679/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_9_valid : cap_relativeHlawka330Band2Box0240_9.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_9) (p:=(273/80:ℚ)) (caps:=![⟨(6609168687/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6609168687/2000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_10_valid : cap_relativeHlawka330Band2Box0240_10.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_10) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_11_valid : cap_relativeHlawka330Band2Box0240_11.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_11) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0240_12 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0240_12_valid : cap_relativeHlawka330Band2Box0240_12.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0240_12) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0240 : ChartReplay 64 161 13 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative547d160n64 (by decide) (547/387:ℚ) 6608888762532433842484589688985925763782449566286851701602292896948550674608739023141279366613761940902425730231056344274243773386554634751365518517535656014540717855787003546229396386323065245403200245679606563058718493161323621715831507225149072118182878590106479453291953021383503551467146006911907138771873821803309554781333289208744769942152267978120191226471789409662110777070527885775429433192135754927330145724423311569885208164122316791510267175768806655483799801787031179143369863932377236657442007459154430767080469121514229037626967189483748933837619313247805872186553022682936005868464636100980747553874231398084041088613524836785388855479915868270097167445292406749344298916985276833755131215677827848679939526310356349289142397266329727629347386246359098627344270554138481757882999023225757791526828956552777981701598087495316575530303054118386878873827883174601736860526472513319782208269837225300874030909847510254795489391038454905261283265788302403251433972263856251570449022997503506874798055543394813083602389679823458510458140332795621047789486988077527386718453914143955096477032558940813023039379104141835182843028427750936149596808740563098677493206383215277407905683029101907762680587095598927944085290823078468462317984152907619143446827716977085974634850839342116791534584698422312386829230890974324581057991181999949252411751715788194614630846529619051876423376372306761153692850649710094820997376399180666134925892273012209377119285699559359999487400132346166274276107819018493043710946904218327309388221055876737871876846147670073773862176719550002862661908215048508919474450020846626121888834070534612914213545106562793863799492291095440723571044712340564838276888572283887580412875633377713462988930029651623922064803076075331931750393813063250372426889819028553261240291027887898531475451590944161867999553043493527911527509233888314470600556707221542326057077155728064573502359609977196106706481772844297023859407322926838836183847708668464899558674983744612449573045140941874261629695411660011941355076661466448244527330482312756412235997943667448942489650575657706927650628935389895221516771268938084768586060504152012271835256615829731009988069885701733808383968075341699164237054387877966457287636573826318684415719760361682445858110599131388036475257053853059848547445392330279930606241513104522307466940292320213917038476676159203862883919391081223584334710587445918322295797111173456641946681278050992621328475098556792595873580106303736333287476582018467759774878305669259022037205042157775553882425275999515044067965403270190459661921876554988663460174364068536496031815019976788516131036761254844800642353386535855898522071017661423295134143892923509488653445729263334207874644096704826924704794549928253916711085078810248807895692773711279070115693438326581624748213910437793954916310310415654388693674497242828758367555955337981894732016141536112406820758083777146995993129802815055016328413524189431862075216629581557557728128978590496690480382519244585896096894451258721400292137793242936250701220748701925588644184388328569005764991468266082639766304587945283790669155293762873931225596785959160932117040446786303011739872707667702204459671408517155656661802415145533034530405254442040829289615049535957934169543303026997843231946235496622729154357469740971950362941996634713959482244508019225459122392995406225210233888095216000765910473270858982885046923738166970287271339065029843382801588102880238544456211059874873389128590791030597195712894463231094920771080419481352402259428650408659432806187172480565751625164027125269887437625640737647648953550803247533028764392839439571372040937098294309753216006155713770736077575681513602058443506811933800042208059004760307260244012012935970867200834800588110231430758060735504123046614880133705395854527028353021767766304127307309327980720670369655267756758179142043163013331544769352495389948533601742774797321989272282310278436378647106410536484125545372835263852215632037715202845464514053152248902458537869487637361402435061371579471679738585114481663592854115866060002148845123846039463942265547794622311076500112758209910196020149075683017712977547556746463659923 j.val
  caps := ![cap_relativeHlawka330Band2Box0240_0,cap_relativeHlawka330Band2Box0240_1,cap_relativeHlawka330Band2Box0240_2,cap_relativeHlawka330Band2Box0240_3,cap_relativeHlawka330Band2Box0240_4,cap_relativeHlawka330Band2Box0240_5,cap_relativeHlawka330Band2Box0240_6,cap_relativeHlawka330Band2Box0240_7,cap_relativeHlawka330Band2Box0240_8,cap_relativeHlawka330Band2Box0240_9,cap_relativeHlawka330Band2Box0240_10,cap_relativeHlawka330Band2Box0240_11,cap_relativeHlawka330Band2Box0240_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0240_0 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856280541584939579048095402803720148553640361275837922913509783964775808846204416779637945026538817787349174265346298998616837436657010805505931751953100722292902176342077207352846759847090994492336304115416188836026049753875118915147191957819648 (-245394941066835133165149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_1 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855856471495167823605781128941598359943094832080906832594609132592474251008496922415520255408312445572752243486972904837627559684315739457895792040959995423026199652554644619371747724975228750749786580935499385832420085462748004308701739817136256 (-245367955377194514690149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_2 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856291481296118787870946987024975864815584168384527880772647200737773679831445633672847582573596097723120262037261548868976702572895381338726506825488650172542588424983719693160811880105365390146697615253612065503252883713099621151876561289318656 (-245395637126144479215149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_3 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855925339581732295440737290245327409935481232958104734408057398417272323244918485586682733367748785471434132216774935033056302640649917181751422175888249140165567219338157494661348677494342036077694280715975779119399473906003525950174043839631618 (-490744678277363688940149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_4 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3843900617429288136083182844720004701093719504357003016683377931453637106326974314719864305535074198591138735567220653454263164312663467887282977791761504627498692718495862771181886009132074916975441096274845198937610995938121567934276574578757762 (-244607143034442767690149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_5 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856495064111772657365979950752004738236102015903433669769216584867345204937692322983053085963252139426577685068002845925016151136599182032611910239523652249714079417017520255381647768301600682719822259247889663373161073085416402833629610628845829 (-122704295944478634341403/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_6 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856966070771889125234845829796787410513970489866063710875801192094493151762627176609597509175452756335956678393729164342587165502822661268875390295573106701703622091070514312028500864967782742772629258681222587241604677793415965777471862471627008 (-245438562250629327340149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_7 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856237720429753985389246214981280140479795188701818545724778912455821417405474653087958653922982839436446992338968350264838971577983521991293282923681377273937325484413073472977403636300755880243445172273429798352552140043267539325928154224259200 (-245392213993470787965149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_8 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3857086173172474572909345234530578927245969500617158013089646945812994842359618039016285137360313662119554093234636194023550855981699843825746690219686512551713856606394867003934621400169534582277236495156472985832103264259069817643761030942134528 (-122723102800204222727703/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_9 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3857141887558693114223891710931486853231123292053178931487676677823738821063581941242877119468547756848631737432291460491679158700593687465994311158205260372293165202691599264417827862716072455215384042972630425374632784932743522815456901298360576 (-490899505042692610340149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_10 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855160132831696390187979048276068839966730609769200085442248025061326961718973492741943190487567024282484137506435382843609430770210837646776990216468536899110329485841720884030935303793691993503936672195693547778379430977766626114894588355252480 (-245323645347009610074459/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_11 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856885012721439412178696030214858466594597721848002393149425233224497043297417492876403245183115149260236635340950897015473797449693064733698552456192708043831675049032790912457570019466132392208889185495695626966489473808534873404612855069999232 (-490866811188778035720447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_12 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856058621729595942805276274169946722089272991951050698662782216123945130034131254642770492262756541481522945184530000045703410854656332591273230283532444346845688730800741791830017520856823445747628456309629589408262698012176520422740572612038912 (-122690408978482052966511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_13 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855804481820136675770638699903008871005703259960619992355102316607398889548224106434638180761856542611065216556368312117356692182875215814186505618172100462354100641432200577006411617604622157150570516201199503527347527845097315699394050847891584 (-245364646639526870190149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_14 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856479930844641871092674479751455329658196092392961977111043727920314457665323786817858568328000643652091089444809001746926383697671937645481801959788780760516075569735903985386157522802097992341639828065789513760124716876163747078556864432017664 (-98163051613698576375179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_15 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856313699328584310769235692613270189323801622268368529824675557640474803728840799338303862260940519951390514721020505544370234129017581777022224706131327931974166051259923132166134793990550139074487975489798306505862926205843391146201266244260098 (-122698526867845492504011/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_16 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856966904273693504065980521912371955646610492392376267089765795470371517530676622161109730999470385950434095200384846717442915203519050040215057879755520166551012384512778120192897246615320878816191345144298182804508449299412805650453139708604546 (-245438618866916384215149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_17 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855543465520793225978934443932392615814059958347730313612832363004712473772883527491571904266855825175658668973410774069293749173518386403678947842450042601506059762155769757085799432165429822290814535982330674613348074894381882046874443924345092 (-245348041936036472765149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_18 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3856144055664516557702043270554975401307588855425039012057553824704355439068429777239971974581706493410130022326192696755226879852697218925352944329270249910672254507926019328988137328816683385072101782548752750268083318497035736171271609618764036 (-98154501107010168015179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_19 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3857045045067828354138780553537492091809900931896911240352849261914411548128965545389036476236461538067240804575636595947689414754146672351377103949248198236098673969178128294622826559881822768396862600934176921853994831387184240896797363519066372 (-98177436723204189845179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0240_20 : ReplayLeaf 161 13 := (decodeReplayLeaf 16 3855945291531168167243617204968700548762551104127954878387888844577735833397494309541050033671280543280963976475656096870942974724784556004549253950436945994723831657486304535313703866375879981235729874376011523093382504426888300975522386082062466 (-245373610141691109540149/55250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0240 : ChartTree 161 13 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0240_0)
            (.leaf leaf_relativeHlawka330Band2Box0240_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0240_2)
            (.leaf leaf_relativeHlawka330Band2Box0240_3)))
        (.leaf leaf_relativeHlawka330Band2Box0240_4))
      (.leaf leaf_relativeHlawka330Band2Box0240_5))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0240_6)
              (.leaf leaf_relativeHlawka330Band2Box0240_7))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0240_8)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0240_9)
                  (.leaf leaf_relativeHlawka330Band2Box0240_10)))
              (.leaf leaf_relativeHlawka330Band2Box0240_11)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0240_12)
              (.leaf leaf_relativeHlawka330Band2Box0240_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0240_14)
              (.leaf leaf_relativeHlawka330Band2Box0240_15))))
        (.leaf leaf_relativeHlawka330Band2Box0240_16))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0240_17)
            (.leaf leaf_relativeHlawka330Band2Box0240_18))
          (.leaf leaf_relativeHlawka330Band2Box0240_19))
        (.leaf leaf_relativeHlawka330Band2Box0240_20)))

private def supportIndex_relativeHlawka330Band2Box0240 {n : ℕ} (start : ℕ) (h : start+n≤161)
    (j : Fin n) : Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0240_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0240.support (supportIndex_relativeHlawka330Band2Box0240 0 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0240_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0240.support (supportIndex_relativeHlawka330Band2Box0240 64 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0240_through161 : ∀ j : Fin 33, ((model_relativeHlawka330Band2Box0240.support (supportIndex_relativeHlawka330Band2Box0240 128 (by decide) j)).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0240 : ∀ j, ((model_relativeHlawka330Band2Box0240.support j).witness).Valid supportGridRelative547d160n64 (547/387:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0240 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0240_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0240 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0240_through128 a
    rwa [hEq] at hValid
  by_cases ht161 : j.val<161
  · let a : Fin 33 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0240 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0240_through161 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0240_0_valid : leaf_relativeHlawka330Band2Box0240_0.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0240_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_1_valid : leaf_relativeHlawka330Band2Box0240_1.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_2_valid : leaf_relativeHlawka330Band2Box0240_2.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0240_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_3_valid : leaf_relativeHlawka330Band2Box0240_3.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_4_valid : leaf_relativeHlawka330Band2Box0240_4.Valid model_relativeHlawka330Band2Box0240 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0240_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_5_valid : leaf_relativeHlawka330Band2Box0240_5.Valid model_relativeHlawka330Band2Box0240 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0240_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_6_valid : leaf_relativeHlawka330Band2Box0240_6.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0240_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_7_valid : leaf_relativeHlawka330Band2Box0240_7.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_8_valid : leaf_relativeHlawka330Band2Box0240_8.Valid model_relativeHlawka330Band2Box0240 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0240_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_9_valid : leaf_relativeHlawka330Band2Box0240_9.Valid model_relativeHlawka330Band2Box0240 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0240_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_10_valid : leaf_relativeHlawka330Band2Box0240_10.Valid model_relativeHlawka330Band2Box0240 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0240_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_11_valid : leaf_relativeHlawka330Band2Box0240_11.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_12_valid : leaf_relativeHlawka330Band2Box0240_12.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0240_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_13_valid : leaf_relativeHlawka330Band2Box0240_13.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_14_valid : leaf_relativeHlawka330Band2Box0240_14.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0240_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_15_valid : leaf_relativeHlawka330Band2Box0240_15.Valid model_relativeHlawka330Band2Box0240 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0240_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_16_valid : leaf_relativeHlawka330Band2Box0240_16.Valid model_relativeHlawka330Band2Box0240 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0240_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_17_valid : leaf_relativeHlawka330Band2Box0240_17.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0240_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_18_valid : leaf_relativeHlawka330Band2Box0240_18.Valid model_relativeHlawka330Band2Box0240 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0240_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_19_valid : leaf_relativeHlawka330Band2Box0240_19.Valid model_relativeHlawka330Band2Box0240 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0240_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0240_20_valid : leaf_relativeHlawka330Band2Box0240_20.Valid model_relativeHlawka330Band2Box0240 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0240_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0240 : tree_relativeHlawka330Band2Box0240.Valid model_relativeHlawka330Band2Box0240 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0240_0_valid,leaf_relativeHlawka330Band2Box0240_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0240_2_valid,leaf_relativeHlawka330Band2Box0240_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0240_4_valid⟩,leaf_relativeHlawka330Band2Box0240_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0240_6_valid,leaf_relativeHlawka330Band2Box0240_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0240_8_valid,⟨leaf_relativeHlawka330Band2Box0240_9_valid,leaf_relativeHlawka330Band2Box0240_10_valid⟩⟩,leaf_relativeHlawka330Band2Box0240_11_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0240_12_valid,leaf_relativeHlawka330Band2Box0240_13_valid⟩,⟨leaf_relativeHlawka330Band2Box0240_14_valid,leaf_relativeHlawka330Band2Box0240_15_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0240_16_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0240_17_valid,leaf_relativeHlawka330Band2Box0240_18_valid⟩,leaf_relativeHlawka330Band2Box0240_19_valid⟩,leaf_relativeHlawka330Band2Box0240_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0240 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(547/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0240.orders model_relativeHlawka330Band2Box0240.signs := by
    simpa only [model_relativeHlawka330Band2Box0240,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0240.orders model_relativeHlawka330Band2Box0240.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0240.orders model_relativeHlawka330Band2Box0240.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0240.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0240_0_valid
    · exact cap_relativeHlawka330Band2Box0240_1_valid
    · exact cap_relativeHlawka330Band2Box0240_2_valid
    · exact cap_relativeHlawka330Band2Box0240_3_valid
    · exact cap_relativeHlawka330Band2Box0240_4_valid
    · exact cap_relativeHlawka330Band2Box0240_5_valid
    · exact cap_relativeHlawka330Band2Box0240_6_valid
    · exact cap_relativeHlawka330Band2Box0240_7_valid
    · exact cap_relativeHlawka330Band2Box0240_8_valid
    · exact cap_relativeHlawka330Band2Box0240_9_valid
    · exact cap_relativeHlawka330Band2Box0240_10_valid
    · exact cap_relativeHlawka330Band2Box0240_11_valid
    · exact cap_relativeHlawka330Band2Box0240_12_valid
  have hExtra : model_relativeHlawka330Band2Box0240.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0240.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0240,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0240.signs i (model_relativeHlawka330Band2Box0240.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0240 p (273/80 : ℝ) (547/160:ℚ) (547/387:ℚ) supportGridRelative547d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative547d160n64,support_relativeHlawka330Band2Box0240,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0240 valid_relativeHlawka330Band2Box0240
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(547/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0240 p ha hb X h he ht

#print axioms solution
