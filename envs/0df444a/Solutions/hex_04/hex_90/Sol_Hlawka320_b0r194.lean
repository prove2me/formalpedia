-- Prove2me | solution 1 for Hlawka320.b0r194
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:51:56.875272+00:00
-- url     : https://prove2.me/submissions/c8fe3f0b-9c15-4053-93ce-1e9fa0adfa12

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

def gridExponentsRelative1039d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226573860771, 10226573860774), (10454704470499, 10454704470502), (10684378694568, 10684378694571),
  (10915583704242, 10915583704245), (11148306965133, 11148306965136), (11382536226267, 11382536226270), (11618259509701, 11618259509704),
  (11855465100668, 11855465100671), (12094141538209, 12094141538212), (12334277606259, 12334277606262), (12575862325165, 12575862325168),
  (12818884943612, 12818884943615), (13063334930915, 13063334930918), (13309201969686, 13309201969689), (13556475948818, 13556475948821),
  (13805146956800, 13805146956803), (14055205275318, 14055205275321), (14306641373152, 14306641373155), (14559445900321, 14559445900324),
  (14813609682494, 14813609682497), (15069123715633, 15069123715636), (15325979160857, 15325979160860), (15584167339524, 15584167339527),
  (15843679728514, 15843679728517), (16104507955698, 16104507955701), (16366643795596, 16366643795599), (16630079165203, 16630079165206),
  (16894806119976, 16894806119979), (17160816849980, 17160816849983), (17428103676184, 17428103676187), (17696659046889, 17696659046892),
  (17966475534299, 17966475534302), (18237545831215, 18237545831218), (18509862747849, 18509862747852), (18783419208759, 18783419208762),
  (19058208249886, 19058208249889), (19334223015710, 19334223015713), (19611456756489, 19611456756492), (19889902825609, 19889902825612),
  (20169554677018, 20169554677021), (20450405862753, 20450405862756), (20732450030543, 20732450030546), (21015680921502, 21015680921505),
  (21300092367892, 21300092367895), (21585678290963, 21585678290966), (21872432698863, 21872432698866), (22160349684613, 22160349684616),
  (22449423424154, 22449423424157), (22739648174448, 22739648174451), (23031018271642, 23031018271645), (23323528129294, 23323528129297),
  (23617172236642, 23617172236645), (23911945156945, 23911945156948), (24207841525851, 24207841525854), (24504856049837, 24504856049840),
  (24802983504678, 24802983504681), (25102218733975, 25102218733978), (25402556647713, 25402556647716), (25703992220876, 25703992220879),
  (26006520492087, 26006520492090), (26310136562301, 26310136562304), (26614835593522, 26614835593525), (26920612807570, 26920612807573),
  (27227463484868, 27227463484871)
]

def supportGridRelative1039d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1039d320n64[i.val]!⟩

theorem supportGridValidRelative1039d320n64 : supportGridRelative1039d320n64.Valid (1039/719:ℚ) (1039/719:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (519/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2382350167629/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1648675016933/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12382350167629/10000000000000 : ℝ) ^ (519/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12382350167629/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(519/160:ℚ)) ⟨12382350167629, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7015512592281/5000000000000 : ℝ) ^ (519/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7015512592281/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(519/160:ℚ)) ⟨7015512592281, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (519/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(10191373/8650000:ℚ),(24600347/10812500:ℚ),(709413/1000000:ℚ),(2382350167629/10000000000000:ℚ),(1648675016933/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box1940_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(290047/100000000:ℚ),(290047/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_0_valid : cap_relativeHlawka320Band0Box1940_0.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_0) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973025345417/10000000000000:ℚ),(2448019/100000000:ℚ),(289811/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_1_valid : cap_relativeHlawka320Band0Box1940_1.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_1) (p:=(519/160:ℚ)) (caps:=![⟨(5882634411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_2 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9983891695417/10000000000000:ℚ),(1578711/100000000:ℚ),(289811/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_2_valid : cap_relativeHlawka320Band0Box1940_2.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_2) (p:=(519/160:ℚ)) (caps:=![⟨(5882634411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(10958166249/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10958166249/2500000000000:ℚ),(5882634411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_3 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4975646332533/5000000000000:ℚ),(1658663/50000000:ℚ),(289171/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_3_valid : cap_relativeHlawka320Band0Box1940_3.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_3) (p:=(519/160:ℚ)) (caps:=![⟨(10958166249/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10958166249/2500000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973025345417/10000000000000:ℚ),(683963/50000000:ℚ),(2448019/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_4_valid : cap_relativeHlawka320Band0Box1940_4.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_4) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1369033/100000000:ℚ),(290047/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_5_valid : cap_relativeHlawka320Band0Box1940_5.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_5) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973025345417/10000000000000:ℚ),(289811/100000000:ℚ),(2448019/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_6_valid : cap_relativeHlawka320Band0Box1940_6.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_6) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9946097225547/10000000000000:ℚ),(61151/2500000:ℚ),(61151/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_7_valid : cap_relativeHlawka320Band0Box1940_7.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_7) (p:=(519/160:ℚ)) (caps:=![⟨(5882634411/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(5882634411/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1369033/100000000:ℚ),(1369033/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_8_valid : cap_relativeHlawka320Band0Box1940_8.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_8) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(290047/100000000:ℚ),(1369033/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_9_valid : cap_relativeHlawka320Band0Box1940_9.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_9) (p:=(519/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box1940_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973025345417/10000000000000:ℚ),(2448019/100000000:ℚ),(683963/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box1940_10_valid : cap_relativeHlawka320Band0Box1940_10.Valid (519/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box1940_10) (p:=(519/160:ℚ)) (caps:=![⟨(5882634411/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5882634411/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(55723438511/5000000000000:ℚ),(55723438511/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box1940 : ChartReplay 64 160 11 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1039d320n64 (by decide) (1039/719:ℚ) 84459079140893911922550666954137101741263082672749379010553690090954090937460035237071237949990300437043354227546557284028302127825048371768211860509186552646876100871425073031623788109680754531342306200136523574331913446164129201378121664302094478064705810681153502239687409762610343531648311130092434284540367868271038045485702488387726867768147769479695092027011134905211357276838348032656746120586417818440486497804964156076984711083706638149855703551977013786613397801374034132763849029130017851979678978119207134492420970987041948826654095529849563460498649821216420122639514095443210782129309940461990017340820652162563424998742440782450720748789500652377175920511795357794939470113788034433196874803066504747980813034203008131993854281024737662189341698038531435694935064953892162189746020716916511209600089196997212058436315148881730468505741503826572603596577845102328558089732551389456266964793720024733747908990589018819885111643488675636324308291627593666196676641355216259554502927272512853776447929208083802850190896077983606171959596109051056503631689852883597457758623956147814740533069240353207200141839503187668439798944289179884359804842623801149948621417279495055004869502693566860130670520439964787006319510434677043014708770839886022216433406404110111838815434902483167652767188211091907943557918296093505972863419733681747823637702543540269767906399550179323570584967447838153982086701940719376569726948704289116298395662231924205155898505186677521597856589926196777033875689227087057359468192841418467152448741304732007522693595934086174528263505192852496728046784187480027000374497691252865082593286643848052116430105742047975952619713114058014969657482924344437452786751624035120122021166719177813171814365545737788000269299138599391892227931648523763941601928402178891409602741976880300964137992882258964534481078048528764134387749819871727099972450198794464113800806608468983719724189027551166856264744614820728062760874921951325244151660859970258605906069637073239420682848367144453061413066917395195547608518859694419390056162745454398915716552045491749220288296985971819999440693517085719863841771624192457297218459115981195788221097603829542696887811722489526724808738341345407929490834349286530928046111406341567810363557819107523158710014350724746835091840244746524613691653567130469404622533105537320130655244685705163812507498457700571972295360791942032648848205837624798830374205068217326268279241800236463136050580359533761793368372541767506979818071156103238992670727320562424741112840554218651029238398468833539163618729492320736063987110747097704863119932464903938887612067827260064337385696651526224828287899247718606593410588445428549268682439519035210508277669497570252008482101756737399953076522902155137367818187917697056121291054148567961848494847483510314903040563327612406205052458861724798573182965517744334435244213553361357670296855744447341788741888234129194073351105688083465015260471827630904455270954951035065650517858278207352209883630329533125164292879317268461068624930415052274550777351106229897950609092883142465583402533202248693691033821956237278804829637648396422792558945515259014064561697070562282795647932156260185091850303706961385980706615571929930145285990288060992319587019903159789522666454374991592626508179967169463710976712095018391750741131425745716933069508221840269965374149552241296572977787600937066728989113703230670252361223499111106463072225333384855989430343277097079592830788392994299069192757512379116666328783271601533771552646872841162417403412431310941570634752438972753935350697432806769616312020813617787608367055249219988685923172256238414428476768404896591377623184137703500852847297083565940930985214239555261260763164426358297409604506429017696011297687746869588683169460569235455698227248941722524454201767013304694821922690756385436249625213755059554768548700177601225097317396151417566077130903931324385533749175980733569687551437106308173197824636445606269213283410747264196454634252077190768220843781224225353818597125522591541947454506641433234897035644088889945560924028017908555847190165820998036295340094730750311767578146374448948917459 j.val
  caps := ![cap_relativeHlawka320Band0Box1940_0,cap_relativeHlawka320Band0Box1940_1,cap_relativeHlawka320Band0Box1940_2,cap_relativeHlawka320Band0Box1940_3,cap_relativeHlawka320Band0Box1940_4,cap_relativeHlawka320Band0Box1940_5,cap_relativeHlawka320Band0Box1940_6,cap_relativeHlawka320Band0Box1940_7,cap_relativeHlawka320Band0Box1940_8,cap_relativeHlawka320Band0Box1940_9,cap_relativeHlawka320Band0Box1940_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box1940_0 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532026486410730437964125015807440921949473332165792376123940493027818227330431577055619853041630628942774790605047964223462283710276760890754034160187617789989020241307827203362908246876345725924266394979936427857826380644882973173346487427191040 (-351888239708710495862021/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_1 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3530813220347122724769582934173482325978893766348656351349844085783409981775994277131339610070426939333090118774075117292866190957592041720834452691791625340678786133813905901879491876913598762272696283116770692147840396563860398231618223966396544 (-43970921358731784311967/10812500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_2 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531774117692605006738882346073733533820459396485459778528509322812409783150284470044573319151751269109917586202884221845268818932932427093553495415044140307405071029595234542787767630651834259767394257883514531723436702898492271048457695184867584 (-175931549534202184384889/43250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_3 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3530687543903221721350791393243809782298071884659785079764056156987472407916656540539601725356644911888653629689223462888256979529649191089600771849634512565947505832542764088800449832535200292291739394078609645661542654690896125646153380166934656 (-70350968669399979674493/17300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_4 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532917291463873070771804044071158574594737207164145435133471988310441904041158349194570857746586537763087273358218470061008849232062622499793096578371963796764478245177808844335484001217886786515007067863775077668274635389234055947454324869484800 (-1759884961660949763/432500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_5 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531712751122277197662643787931846708751340918947419822007366366583556781784610585031531635029112155593594058774963359460229793060865451810759646100328418474917881736422962721092734943513110954866807533503309782392969849219843386671131901666185344 (-351856987139131989/86500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_6 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532705634099491572942414025913197282411190538746046191051395146046555247653202894603494903836892797664114921269050073657875519943157442329007536531491285538805839921121045990612287484913443606795015336483976280016379270486944686585888067181924608 (-7039118104469175747/1730000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_7 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3530975492729610912387558998999174452703050897459624031379135562191917816843938051277496397557146830619378662694421765221244288352432548455995635795637346550295723180808654636681274980019169698521376122988002509144074134383465566080387799437857024 (-351783532499153333712021/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_8 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532151537728278268416907743651604191990638174112406842137612126070387126663904350194053690747850059423782328088225296170647780963787513215075197419726532636856165208252014812286982975035486781455040981558017421876975189344292251464304723400487040 (-14076028127023071/3460000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_9 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532238664713739202401281191229283395438420622817258005173899934441268798588574901608324596187115299563391145374451124125325781307537386967852514744945132094538213182642977960645998809228931172719695334611220681633229429850753455386604598552457346 (-175954689967872278359889/43250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_10 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532397108197314145069849131228198642484961244397851115637245070373274725234953542534348710445184037595506198530484171923639992076823017683474292392835193545868511181190755897873010313010998758800668588882691133671568930630323429230458633346404613 (-351925175372658999431799/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_11 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532195166338337101413630435629953648272280606471589124981132159567529511964035544783957370547001544433192745321244092227984641268858628731555764864600854913667069640051390637901808917814602549005034919001150172582153055281502116630780604466385157 (-43988131252121054018217/10812500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_12 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531417847765210373600940558141683298868176035651239720608673598901972061114787187487559675931936502049447852164851060693912181521756861820689409823093180844743517678966631001475781262175040001317207184381135198391256672869800406837955690049097984 (-351827601979035401624529/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_13 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531112994480357073535330004651295956939408209049673777208385174910771346014873577087688815817936414778716625264160599816856614676492092844155743424857364220481560888688567745048270267441918326165467086396785724282158116527914824748971488188354817 (-351797237580873220307757/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_14 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531572332115216182601808428454068236324032047067228044789892468820716934766904434698957174744243404188977884950951302514800507094837236303049871081609842872763792261047343377092581930540008235398836640206513257832404843176463129777336440244195584 (-175921498742814507509889/43250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_15 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531216843595763140760967708462334079588562551267490556776553184727461238737970190239004273781049950256096683304344666206745469403940837137352504796363167047618009025005445722604751302465149209051945665420092113613869363807617135315928365903171841 (-351807584726908156799513/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_16 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531517294949213337989159693879125946905607564690280359219951734623621743301477433989862554870786780979842124570863745779267830826355000906370265748926236313444236526648398890919689774724236375051923275259198175601681805130566071097675095766868098 (-7036750339333243317/1730000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_17 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532968916481865011592154596166806672757442964359076944076237716442973882882768352720964599345251369627436126408016986179977620392398412843412294622272074935758058429055312021476618897508660606558710447177497137965966691730462197225261783144255752 (-351982141144131353157757/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_18 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3531700196501353060645039159937463091991249005063621999553338342580120219889690103321965625652207945785522179418552008163125172443046105807505297658702631827545372192860082425078108987536777413690528917132807172878474184831649365693721736554270976 (-1407422943153388677/346000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_19 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3530087292369605886685418696887686854509358809624799365087593471657411692943351516288976092337721660751783168954510504030076418542195823375687113912779900099745523762893782168177968046751899250145591351023533940156028656280168918010004436836937856 (-351695050395203218592243/86500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_20 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3532197093811259051863818556728813234651111067835512712553003629354897196838842800561122224025628017291809746398658797171667112699324025924755820142067927500528845458392157184107215658991458855297881403717187281942439346928203237184270374589485317 (-879763108702954107/216250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box1940_21 : ReplayLeaf 160 11 := (decodeReplayLeaf 16 3530802410870600772783319016909323915706858964844077794199926403688852211471846628848179595755115221548281417891501333200470156346152855940502161448416653379132800526131287019436901646906586385108223356118248985755757883013104193559153697321173122 (-351766293711120920992243/86500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box1940 : ChartTree 160 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box1940_0)
              (.leaf leaf_relativeHlawka320Band0Box1940_1))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box1940_2)
              (.leaf leaf_relativeHlawka320Band0Box1940_3)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box1940_4)
              (.leaf leaf_relativeHlawka320Band0Box1940_5))
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band0Box1940_6)
                (.leaf leaf_relativeHlawka320Band0Box1940_7))
              (.leaf leaf_relativeHlawka320Band0Box1940_8))))
        (.leaf leaf_relativeHlawka320Band0Box1940_9))
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band0Box1940_10)
            (.leaf leaf_relativeHlawka320Band0Box1940_11))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box1940_12)
              (.leaf leaf_relativeHlawka320Band0Box1940_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0Box1940_14)
              (.leaf leaf_relativeHlawka320Band0Box1940_15))))
        (.leaf leaf_relativeHlawka320Band0Box1940_16)))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0Box1940_17)
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0Box1940_18)
            (.leaf leaf_relativeHlawka320Band0Box1940_19))
          (.leaf leaf_relativeHlawka320Band0Box1940_20))
        (.leaf leaf_relativeHlawka320Band0Box1940_21)))

private def supportIndex_relativeHlawka320Band0Box1940 {n : ℕ} (start : ℕ) (h : start+n≤160)
    (j : Fin n) : Fin 160 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box1940_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box1940.support (supportIndex_relativeHlawka320Band0Box1940 0 (by decide) j)).witness).Valid supportGridRelative1039d320n64 (1039/719:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box1940_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box1940.support (supportIndex_relativeHlawka320Band0Box1940 64 (by decide) j)).witness).Valid supportGridRelative1039d320n64 (1039/719:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box1940_through160 : ∀ j : Fin 32, ((model_relativeHlawka320Band0Box1940.support (supportIndex_relativeHlawka320Band0Box1940 128 (by decide) j)).witness).Valid supportGridRelative1039d320n64 (1039/719:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box1940 : ∀ j, ((model_relativeHlawka320Band0Box1940.support j).witness).Valid supportGridRelative1039d320n64 (1039/719:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box1940 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box1940_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box1940 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box1940_through128 a
    rwa [hEq] at hValid
  by_cases ht160 : j.val<160
  · let a : Fin 32 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box1940 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box1940_through160 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box1940_0_valid : leaf_relativeHlawka320Band0Box1940_0.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_1_valid : leaf_relativeHlawka320Band0Box1940_1.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_2_valid : leaf_relativeHlawka320Band0Box1940_2.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_3_valid : leaf_relativeHlawka320Band0Box1940_3.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_4_valid : leaf_relativeHlawka320Band0Box1940_4.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_5_valid : leaf_relativeHlawka320Band0Box1940_5.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_6_valid : leaf_relativeHlawka320Band0Box1940_6.Valid model_relativeHlawka320Band0Box1940 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box1940_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_7_valid : leaf_relativeHlawka320Band0Box1940_7.Valid model_relativeHlawka320Band0Box1940 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box1940_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_8_valid : leaf_relativeHlawka320Band0Box1940_8.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_9_valid : leaf_relativeHlawka320Band0Box1940_9.Valid model_relativeHlawka320Band0Box1940 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0Box1940_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_10_valid : leaf_relativeHlawka320Band0Box1940_10.Valid model_relativeHlawka320Band0Box1940 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0Box1940_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_11_valid : leaf_relativeHlawka320Band0Box1940_11.Valid model_relativeHlawka320Band0Box1940 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0Box1940_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_12_valid : leaf_relativeHlawka320Band0Box1940_12.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_13_valid : leaf_relativeHlawka320Band0Box1940_13.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_14_valid : leaf_relativeHlawka320Band0Box1940_14.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_15_valid : leaf_relativeHlawka320Band0Box1940_15.Valid model_relativeHlawka320Band0Box1940 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_16_valid : leaf_relativeHlawka320Band0Box1940_16.Valid model_relativeHlawka320Band0Box1940 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0Box1940_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_17_valid : leaf_relativeHlawka320Band0Box1940_17.Valid model_relativeHlawka320Band0Box1940 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box1940_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_18_valid : leaf_relativeHlawka320Band0Box1940_18.Valid model_relativeHlawka320Band0Box1940 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0Box1940_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_19_valid : leaf_relativeHlawka320Band0Box1940_19.Valid model_relativeHlawka320Band0Box1940 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0Box1940_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_20_valid : leaf_relativeHlawka320Band0Box1940_20.Valid model_relativeHlawka320Band0Box1940 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0Box1940_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box1940_21_valid : leaf_relativeHlawka320Band0Box1940_21.Valid model_relativeHlawka320Band0Box1940 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box1940) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0Box1940_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box1940 : tree_relativeHlawka320Band0Box1940.Valid model_relativeHlawka320Band0Box1940 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box1940_0_valid,leaf_relativeHlawka320Band0Box1940_1_valid⟩,⟨leaf_relativeHlawka320Band0Box1940_2_valid,leaf_relativeHlawka320Band0Box1940_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box1940_4_valid,leaf_relativeHlawka320Band0Box1940_5_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box1940_6_valid,leaf_relativeHlawka320Band0Box1940_7_valid⟩,leaf_relativeHlawka320Band0Box1940_8_valid⟩⟩⟩,leaf_relativeHlawka320Band0Box1940_9_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0Box1940_10_valid,leaf_relativeHlawka320Band0Box1940_11_valid⟩,⟨⟨leaf_relativeHlawka320Band0Box1940_12_valid,leaf_relativeHlawka320Band0Box1940_13_valid⟩,⟨leaf_relativeHlawka320Band0Box1940_14_valid,leaf_relativeHlawka320Band0Box1940_15_valid⟩⟩⟩,leaf_relativeHlawka320Band0Box1940_16_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box1940_17_valid,⟨⟨⟨leaf_relativeHlawka320Band0Box1940_18_valid,leaf_relativeHlawka320Band0Box1940_19_valid⟩,leaf_relativeHlawka320Band0Box1940_20_valid⟩,leaf_relativeHlawka320Band0Box1940_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box1940 (p : ℝ) (hpa : (519/160 : ℝ)≤p) (hpb : p≤(1039/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (10191373/8650000 : ℝ) (24600347/10812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box1940.orders model_relativeHlawka320Band0Box1940.signs := by
    simpa only [model_relativeHlawka320Band0Box1940,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box1940.orders model_relativeHlawka320Band0Box1940.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box1940.orders model_relativeHlawka320Band0Box1940.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box1940.caps j).Valid (519/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box1940_0_valid
    · exact cap_relativeHlawka320Band0Box1940_1_valid
    · exact cap_relativeHlawka320Band0Box1940_2_valid
    · exact cap_relativeHlawka320Band0Box1940_3_valid
    · exact cap_relativeHlawka320Band0Box1940_4_valid
    · exact cap_relativeHlawka320Band0Box1940_5_valid
    · exact cap_relativeHlawka320Band0Box1940_6_valid
    · exact cap_relativeHlawka320Band0Box1940_7_valid
    · exact cap_relativeHlawka320Band0Box1940_8_valid
    · exact cap_relativeHlawka320Band0Box1940_9_valid
    · exact cap_relativeHlawka320Band0Box1940_10_valid
  have hExtra : model_relativeHlawka320Band0Box1940.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box1940.extra.bound := by
    simp only [model_relativeHlawka320Band0Box1940,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box1940.signs i (model_relativeHlawka320Band0Box1940.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box1940 p (519/160 : ℝ) (1039/320:ℚ) (1039/719:ℚ) supportGridRelative1039d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1039d320n64,support_relativeHlawka320Band0Box1940,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box1940 valid_relativeHlawka320Band0Box1940
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (519/160 : ℝ)≤p) (hb : p≤(1039/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (10191373/8650000 : ℝ) (24600347/10812500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box1940 p ha hb X h he ht

#print axioms solution
