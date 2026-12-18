-- Prove2me | solution 1 for RobustTrust.psi_solution_unique_in_D
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:52:07.372061+00:00
-- url     : https://prove2.me/submissions/fb4907e9-c19e-484b-80b5-1065197884ca

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary

open MeasureTheory Set intervalIntegral
set_option linter.unusedSectionVars false

namespace RobustTrust
namespace P1A

section dens
variable {dens : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)

/-- `∫_u^v (x - l) τ(x) dx`. -/
noncomputable def I (dens : ℝ → ℝ) (u v l : ℝ) : ℝ := ∫ x in u..v, (x - l) * dens x

include hd

lemma ii (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => (x - l) * dens x) volume u v :=
  (((continuousOn_id.sub continuousOn_const).mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma id0 {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable dens volume u v :=
  (hd.mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma id1 {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => x * dens x) volume u v :=
  ((continuousOn_id.mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

lemma split (l : ℝ) {u v w : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) : I dens u v l + I dens v w l = I dens u w l :=
  integral_add_adjacent_intervals (ii hd l hu hv) (ii hd l hv hw)

lemma Ieq (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    I dens u v l = (∫ x in u..v, x * dens x) - l * ∫ x in u..v, dens x := by
  unfold I
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (id1 hd hu hv) ((id0 hd hu hv).const_mul l)]
  congr 1; funext x; ring

include hdp

lemma dpos {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
    0 < ∫ x in u..v, dens x :=
  intervalIntegral_pos_of_pos_on (id0 hd hu hv)
    (fun x hx => hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩) huv

lemma dnn {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    0 ≤ ∫ x in u..v, dens x :=
  integral_nonneg huv (fun x hx => (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma mono_l {l l' u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : l ≤ l') : I dens u v l' ≤ I dens u v l :=
  integral_mono_on huv (ii hd l' hu hv) (ii hd l hu hv) (fun x hx =>
    mul_le_mul_of_nonneg_right (by linarith) (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma pos {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v)
    (hl : l ≤ u) : 0 < I dens u v l :=
  intervalIntegral_pos_of_pos_on (ii hd l hu hv) (fun x hx =>
    mul_pos (by linarith [hx.1]) (hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩)) huv

lemma neg {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v)
    (hl : v ≤ l) : I dens u v l < 0 := by
  have : 0 < ∫ x in u..v, -((x - l) * dens x) :=
    intervalIntegral_pos_of_pos_on (ii hd l hu hv).neg (fun x hx => by
      have := hdp x ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩
      have : (x - l) * dens x < 0 := mul_neg_of_neg_of_pos (by linarith [hx.2]) this
      linarith) huv
  rw [intervalIntegral.integral_neg] at this
  unfold I; linarith

lemma nonneg {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : l ≤ u) : 0 ≤ I dens u v l :=
  integral_nonneg huv (fun x hx =>
    mul_nonneg (by linarith [hx.1]) (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le)

lemma nonpos {l u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (hl : v ≤ l) : I dens u v l ≤ 0 := by
  have : 0 ≤ ∫ x in u..v, -((x - l) * dens x) :=
    integral_nonneg huv (fun x hx => by
      have := (hdp x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩).le
      have : (x - l) * dens x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) this
      linarith)
  rw [intervalIntegral.integral_neg] at this
  unfold I; linarith

end dens

section V
variable {V : ℝ → ℝ} (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)

include hVi

lemma Vi {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable V volume u v :=
  hVi.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hu hv)

lemma xVi {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => x * V x) volume u v :=
  (Vi hVi hu hv).continuousOn_mul continuousOn_id

lemma lVi (l : ℝ) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => (x - l) * V x) volume u v :=
  (Vi hVi hu hv).continuousOn_mul (continuousOn_id.sub continuousOn_const)

include hVp

lemma V0pos {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
    0 < ∫ x in u..v, V x :=
  intervalIntegral_pos_of_pos_on (Vi hVi hu hv)
    (fun x hx => hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩) huv

lemma V0nn {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) :
    0 ≤ ∫ x in u..v, V x := by
  rcases huv.eq_or_lt with h | h
  · subst h; simp
  · exact (V0pos hVi hVp hu hv h).le

/-- `∫_u^v x V ≤ h ∫_u^v V` when `v ≤ h`. -/
lemma xV_le {u v h : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) (hh : v ≤ h) :
    (∫ x in u..v, x * V x) ≤ h * ∫ x in u..v, V x := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on_of_le_Ioo huv (xVi hVi hu hv) ((Vi hVi hu hv).const_mul h)
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.2])
      (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩).le)

lemma xV_ge {u v l : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v) (hl : l ≤ u) :
    l * (∫ x in u..v, V x) ≤ ∫ x in u..v, x * V x := by
  rw [← intervalIntegral.integral_const_mul]
  exact integral_mono_on_of_le_Ioo huv ((Vi hVi hu hv).const_mul l) (xVi hVi hu hv)
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.1])
      (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩).le)

lemma xV_gt {u v l : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) (hl : l ≤ u) :
    l * (∫ x in u..v, V x) < ∫ x in u..v, x * V x := by
  have h := intervalIntegral_pos_of_pos_on (lVi hVi l hu hv)
    (fun x hx => mul_pos (by linarith [hx.1]) (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩)) huv
  have e : (∫ x in u..v, (x - l) * V x) = (∫ x in u..v, x * V x) - l * ∫ x in u..v, V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (xVi hVi hu hv) ((Vi hVi hu hv).const_mul l)]
    congr 1; funext x; ring
  linarith

lemma xV_lt {u v h : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u < v) (hh : v ≤ h) :
    (∫ x in u..v, x * V x) < h * ∫ x in u..v, V x := by
  have hpos := intervalIntegral_pos_of_pos_on ((lVi hVi h hu hv).neg)
    (fun x hx => by
      have := mul_neg_of_neg_of_pos (show x - h < 0 by linarith [hx.2])
        (hVp x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩)
      simp only [Pi.neg_apply]; linarith) huv
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hpos
  have e : (∫ x in u..v, (x - h) * V x) = (∫ x in u..v, x * V x) - h * ∫ x in u..v, V x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (xVi hVi hu hv) ((Vi hVi hu hv).const_mul h)]
    congr 1; funext x; ring
  linarith

lemma cut_eq {l h : ℝ} (hlt : l < h) :
    cutoffB V l h = (∫ x in l..h, x * V x) / (∫ x in l..h, V x) := if_pos hlt

lemma cut_gt {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlt : l < h) :
    l < cutoffB V l h := by
  rw [cut_eq hVi hVp hlt, lt_div_iff₀ (V0pos hVi hVp hl hh hlt)]
  exact xV_gt hVi hVp hl hh hlt le_rfl

lemma cut_lt {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlt : l < h) :
    cutoffB V l h < h := by
  rw [cut_eq hVi hVp hlt, div_lt_iff₀ (V0pos hVi hVp hl hh hlt)]
  exact xV_lt hVi hVp hl hh hlt le_rfl

lemma cut_ge {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) :
    l ≤ cutoffB V l h := by
  rcases hlh.eq_or_lt with e | e
  · subst e; simp [cutoffB]
  · exact (cut_gt hVi hVp hl hh e).le

lemma cut_le {l h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) :
    cutoffB V l h ≤ h := by
  rcases hlh.eq_or_lt with e | e
  · subst e; simp [cutoffB]
  · exact (cut_lt hVi hVp hl hh e).le

lemma cut_mono_hi {l h h' : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hh' : h' ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) (hhh : h ≤ h') : cutoffB V l h ≤ cutoffB V l h' := by
  rcases hlh.eq_or_lt with e | e
  · subst e
    rw [show cutoffB V l l = l by simp [cutoffB]]
    exact cut_ge hVi hVp hl hh' hhh
  have e' : l < h' := e.trans_le hhh
  rw [cut_eq hVi hVp e, cut_eq hVi hVp e', div_le_div_iff₀ (V0pos hVi hVp hl hh e)
    (V0pos hVi hVp hl hh' e')]
  rw [← integral_add_adjacent_intervals (Vi hVi hl hh) (Vi hVi hh hh'),
    ← integral_add_adjacent_intervals (xVi hVi hl hh) (xVi hVi hh hh')]
  have hI0 := V0pos hVi hVp hl hh e
  have hJ0 := V0nn hVi hVp hh hh' hhh
  have hI1 := xV_le hVi hVp hl hh e.le le_rfl
  have hJ1 := xV_ge hVi hVp hh hh' hhh le_rfl
  set I0 := ∫ x in l..h, V x
  set J0 := ∫ x in h..h', V x
  set I1 := ∫ x in l..h, x * V x
  set J1 := ∫ x in h..h', x * V x
  nlinarith [mul_le_mul_of_nonneg_left hJ1 hI0.le, mul_le_mul_of_nonneg_left hI1 hJ0]

lemma cut_mono_lo {l l' h : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hl' : l' ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hll : l ≤ l') (hlh : l' ≤ h) : cutoffB V l h ≤ cutoffB V l' h := by
  rcases hlh.eq_or_lt with e | e
  · subst e
    rw [show cutoffB V l' l' = l' by simp [cutoffB]]
    exact cut_le hVi hVp hl hl' hll
  have e' : l < h := hll.trans_lt e
  rw [cut_eq hVi hVp e, cut_eq hVi hVp e', div_le_div_iff₀ (V0pos hVi hVp hl hh e')
    (V0pos hVi hVp hl' hh e)]
  rw [← integral_add_adjacent_intervals (Vi hVi hl hl') (Vi hVi hl' hh),
    ← integral_add_adjacent_intervals (xVi hVi hl hl') (xVi hVi hl' hh)]
  have hI0 := V0pos hVi hVp hl' hh e
  have hK0 := V0nn hVi hVp hl hl' hll
  have hI1 := xV_ge hVi hVp hl' hh e.le le_rfl
  have hK1 := xV_le hVi hVp hl hl' hll le_rfl
  set I0 := ∫ x in l'..h, V x
  set K0 := ∫ x in l..l', V x
  set I1 := ∫ x in l'..h, x * V x
  set K1 := ∫ x in l..l', x * V x
  nlinarith [mul_le_mul_of_nonneg_left hK1 hI0.le, mul_le_mul_of_nonneg_left hI1 hK0]

end V


section main
variable {dens V : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)
  (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < V x)

/-- `Ψ₁` with the cutoff replaced by a free variable `b`. -/
noncomputable def G (dens : ℝ → ℝ) (α l b : ℝ) : ℝ := α * I dens 0 l l + (1 - α) * I dens b 1 l
/-- `Ψ₂` with the cutoff replaced by a free variable `b`. -/
noncomputable def H (dens : ℝ → ℝ) (α h b : ℝ) : ℝ := α * I dens h 1 h + (1 - α) * I dens 0 b h

lemma mem0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma mem1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

include hd hdp in
lemma G_lt {α l1 l2 b1 b2 : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hl1 : l1 ∈ Icc (0:ℝ) 1)
    (hl2 : l2 ∈ Icc (0:ℝ) 1) (hb1 : b1 ∈ Icc (0:ℝ) 1) (hb2 : b2 ∈ Icc (0:ℝ) 1)
    (hl : l1 < l2) (hb : b1 ≤ b2) (hlb : l1 ≤ b1) : G dens α l2 b2 < G dens α l1 b1 := by
  have e1 := split hd l2 mem0 hl1 hl2
  have a1 := mono_l hd hdp mem0 hl1 hl1.1 hl.le
  have a2 := neg hd hdp hl1 hl2 hl le_rfl
  have b1' := mono_l hd hdp hb2 mem1 hb2.2 hl.le
  have e2 := split hd l1 hb1 hb2 mem1
  have b2' := nonneg hd hdp hb1 hb2 hb hlb
  have hA : I dens 0 l2 l2 < I dens 0 l1 l1 := by linarith
  have hB : I dens b2 1 l2 ≤ I dens b1 1 l1 := by linarith
  unfold G
  nlinarith [mul_lt_mul_of_pos_left hA hα0, mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 1 - α)]

include hd hdp in
lemma H_lt {α h1 h2 b1 b2 : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hh1 : h1 ∈ Icc (0:ℝ) 1)
    (hh2 : h2 ∈ Icc (0:ℝ) 1) (hb1 : b1 ∈ Icc (0:ℝ) 1) (hb2 : b2 ∈ Icc (0:ℝ) 1)
    (hh : h1 < h2) (hb : b1 ≤ b2) (hbh : b2 ≤ h2) : H dens α h2 b2 < H dens α h1 b1 := by
  have a1 := mono_l hd hdp hh2 mem1 hh2.2 hh.le
  have e1 := split hd h1 hh1 hh2 mem1
  have a2 := pos hd hdp hh1 hh2 hh le_rfl
  have e2 := split hd h2 mem0 hb1 hb2
  have b1' := nonpos hd hdp hb1 hb2 hb hbh
  have b2' := mono_l hd hdp mem0 hb1 hb1.1 hh.le
  have hA : I dens h2 1 h2 < I dens h1 1 h1 := by linarith
  have hB : I dens 0 b2 h2 ≤ I dens 0 b1 h1 := by linarith
  unfold H
  nlinarith [mul_lt_mul_of_pos_left hA hα0, mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 1 - α)]

include hd hdp hVi hVp in
/-- Conditions (8) and (9) have no solution with `μ̲ < μ̄` when `α ≤ 1/2`. -/
theorem no_sol {α lo hi : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (h0 : 0 ≤ lo) (hlh : lo < hi)
    (h1 : hi ≤ 1) (hG : G dens α lo (cutoffB V lo hi) = 0) (hH : H dens α hi (cutoffB V lo hi) = 0) :
    False := by
  have hl : lo ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
  have hh : hi ∈ Icc (0:ℝ) 1 := ⟨by linarith, h1⟩
  have hcl := cut_gt hVi hVp hl hh hlh
  have hch := cut_lt hVi hVp hl hh hlh
  set c := cutoffB V lo hi
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  unfold G at hG; unfold H at hH
  -- (a)
  have ea := split hd c mem0 hl hc
  have a1 := mono_l hd hdp mem0 hl h0 hcl.le
  have a2 := nonpos hd hdp hl hc hcl.le le_rfl
  -- (b)
  have eb := split hd c hc hh mem1
  have b1 := nonneg hd hdp hc hh hch.le le_rfl
  have b2 := mono_l hd hdp hh mem1 h1 hch.le
  -- (c)
  have c1 : I dens c 1 c < I dens c 1 lo := by
    rw [Ieq hd c hc mem1, Ieq hd lo hc mem1]
    have := dpos hd hdp hc mem1 (by linarith)
    nlinarith
  -- (d)
  have d1 := mono_l hd hdp mem0 hc hc.1 hch.le
  -- K ≥ 0
  have k1 := nonpos hd hdp mem0 hc hc.1 le_rfl
  have k2 := nonneg hd hdp hc mem1 hc.2 le_rfl
  set K := -I dens 0 c c + I dens c 1 c
  have hLHS : α * (-I dens 0 lo lo + I dens hi 1 hi) ≤ α * K :=
    mul_le_mul_of_nonneg_left (by simp only [K]; linarith) hα0
  have hRHS : (1 - α) * K < (1 - α) * (I dens c 1 lo - I dens 0 c hi) :=
    mul_lt_mul_of_pos_left (by simp only [K]; linarith) (by linarith)
  have hK : α * K ≤ (1 - α) * K := mul_le_mul_of_nonneg_right (by linarith) (by simp only [K]; linarith)
  nlinarith

include hd hdp hVi hVp in
lemma key {α l1 h1 l2 h2 x₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp : (l1, h1) ∈ rectD x₀) (hq : (l2, h2) ∈ rectD x₀)
    (G1 : G dens α l1 (cutoffB V l1 h1) = 0) (H1 : H dens α h1 (cutoffB V l1 h1) = 0)
    (G2 : G dens α l2 (cutoffB V l2 h2) = 0) (H2 : H dens α h2 (cutoffB V l2 h2) = 0)
    (hb : cutoffB V l1 h1 ≤ cutoffB V l2 h2) : l2 ≤ l1 ∧ h2 ≤ h1 := by
  obtain ⟨⟨hp0, hp1⟩, hp2, hp3⟩ := hp
  obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
  simp only at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
  have hl1 : l1 ∈ Icc (0:ℝ) 1 := ⟨hp0, by linarith⟩
  have hh1 : h1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, hp3⟩
  have hl2 : l2 ∈ Icc (0:ℝ) 1 := ⟨hq0, by linarith⟩
  have hh2 : h2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, hq3⟩
  have c1l := cut_ge hVi hVp hl1 hh1 (by linarith)
  have c1h := cut_le hVi hVp hl1 hh1 (by linarith)
  have c2l := cut_ge hVi hVp hl2 hh2 (by linarith)
  have c2h := cut_le hVi hVp hl2 hh2 (by linarith)
  have hc1 : cutoffB V l1 h1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc2 : cutoffB V l2 h2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  constructor
  · by_contra hlt
    push Not at hlt
    have := G_lt hd hdp hα0 hα1.le hl1 hl2 hc1 hc2 hlt hb c1l
    linarith
  · by_contra hlt
    push Not at hlt
    have := H_lt hd hdp hα0 hα1.le hh1 hh2 hc1 hc2 hlt hb c2h
    linarith

include hd hdp hVi hVp in
/-- At most one solution of (8)–(9) in the rectangle `D`. -/
theorem uniq {α x₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {p q : ℝ × ℝ}
    (hp : p ∈ rectD x₀) (hq : q ∈ rectD x₀)
    (h8p : G dens α p.1 (cutoffB V p.1 p.2) = 0) (h9p : H dens α p.2 (cutoffB V p.1 p.2) = 0)
    (h8q : G dens α q.1 (cutoffB V q.1 q.2) = 0) (h9q : H dens α q.2 (cutoffB V q.1 q.2) = 0) :
    p = q := by
  obtain ⟨l1, h1⟩ := p
  obtain ⟨l2, h2⟩ := q
  simp only at h8p h9p h8q h9q
  have mono : ∀ {l1 h1 l2 h2 : ℝ}, (l1, h1) ∈ rectD x₀ → (l2, h2) ∈ rectD x₀ → l2 ≤ l1 →
      h2 ≤ h1 → cutoffB V l2 h2 ≤ cutoffB V l1 h1 := by
    intro l1 h1 l2 h2 hp hq hl hh
    obtain ⟨⟨hp0, hp1⟩, hp2, hp3⟩ := hp
    obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
    simp only at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
    exact (cut_mono_lo hVi hVp ⟨hq0, by linarith⟩ ⟨hp0, by linarith⟩ ⟨by linarith, hq3⟩ hl
      (by linarith)).trans (cut_mono_hi hVi hVp ⟨hp0, by linarith⟩ ⟨by linarith, hq3⟩
        ⟨by linarith, hp3⟩ (by linarith) hh)
  rcases le_total (cutoffB V l1 h1) (cutoffB V l2 h2) with hb | hb
  · obtain ⟨a1, a2⟩ := key hd hdp hVi hVp hα0 hα1 hp hq h8p h9p h8q h9q hb
    have hb' := le_antisymm hb (mono hp hq a1 a2)
    obtain ⟨a3, a4⟩ := key hd hdp hVi hVp hα0 hα1 hq hp h8q h9q h8p h9p hb'.ge
    rw [le_antisymm a1 a3, le_antisymm a2 a4]
  · obtain ⟨a1, a2⟩ := key hd hdp hVi hVp hα0 hα1 hq hp h8q h9q h8p h9p hb
    have hb' := le_antisymm hb (mono hq hp a1 a2)
    obtain ⟨a3, a4⟩ := key hd hdp hVi hVp hα0 hα1 hp hq h8p h9p h8q h9q hb'.ge
    rw [le_antisymm a1 a3, le_antisymm a2 a4]

end main

end P1A
end RobustTrust

open RobustTrust in
theorem solution (dens V : ℝ → ℝ) (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x)
    (hVi : IntervalIntegrable V volume 0 1) (hVp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < V x)
    (α x₀ : ℝ) (hα : 1 / 2 ≤ α) (hα1 : α < 1) (p q : ℝ × ℝ) (hp : p ∈ rectD x₀) (hq : q ∈ rectD x₀)
    (hp1 : ((α * (∫ x in (0 : ℝ)..p.1, (x - p.1) * dens x)) +
        (1 - α) * (∫ x in (cutoffB V p.1 p.2)..1, (x - p.1) * dens x) = 0))
    (hp2 : ((α * (∫ x in p.2..1, (x - p.2) * dens x)) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V p.1 p.2), (x - p.2) * dens x) = 0))
    (hq1 : ((α * (∫ x in (0 : ℝ)..q.1, (x - q.1) * dens x)) +
        (1 - α) * (∫ x in (cutoffB V q.1 q.2)..1, (x - q.1) * dens x) = 0))
    (hq2 : ((α * (∫ x in q.2..1, (x - q.2) * dens x)) +
        (1 - α) * (∫ x in (0 : ℝ)..(cutoffB V q.1 q.2), (x - q.2) * dens x) = 0)) :
    p = q :=
  P1A.uniq hd hdp hVi hVp (by linarith) hα1 hp hq hp1 hp2 hq1 hq2
