-- Prove2me | solution 1 for PauliPureTomo.fact_9
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:55:05.614915+00:00
-- url     : https://prove2.me/submissions/5a13d43a-7027-4760-85ea-d894f01675a4

import Mathlib
import Definitions.hex_ef.hex_ea.Def_PauliPureTomo_Delta
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section
open LindbladTolerant.Testing PauliPureTomo

private lemma p4_norm_proj {n : ℕ} (x : Vec n) (hx : IsUnitVec x) :
    (∑ i, ∑ j, Complex.normSq (proj x i j)) = 1 := by
  unfold IsUnitVec at hx
  simp only [proj, Complex.star_def, map_mul, Complex.normSq_conj, ← Finset.mul_sum, hx, mul_one]

-- The cross term factors into an inner product and its conjugate.
private lemma p4_cross {n : ℕ} (x y : Vec n) :
    (∑ i, ∑ j, (proj x i j * conj (proj y i j)).re) = fidelity x y := by
  have h : (∑ i, ∑ j, proj x i j * conj (proj y i j)) =
      (fidelity x y : ℂ) := by
    rw [fidelity, ← Complex.mul_conj]
    simp only [PauliPureTomo.inner, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [proj, Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re h

private lemma p4_dist {n : ℕ} (x y : Vec n) (hx : IsUnitVec x) (hy : IsUnitVec y) :
    dF x y ^ 2 = 2 - 2 * fidelity x y := by
  unfold dF hsNorm
  rw [Real.sq_sqrt]
  swap
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [Matrix.sub_apply, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, p4_norm_proj x hx, p4_norm_proj y hy, p4_cross]
  ring

private lemma p4_split {m : ℕ} {α : Type*} [AddCommMonoid α] (f : Qubits (m + 1) → α) :
    ∑ z, f z = (∑ z : Qubits m, f (Fin.cons false z)) +
      ∑ z : Qubits m, f (Fin.cons true z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private lemma p4_glue_unit {m : ℕ} (x y : Vec m) (hx : IsUnitVec x) (hy : IsUnitVec y)
    (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) :
    IsUnitVec (glue a b x y) := by
  unfold IsUnitVec at *
  rw [p4_split]
  simpa [glue, map_mul, ← Finset.mul_sum, hx, hy] using h

private lemma p4_glue_inner {m : ℕ} (x y : Vec m) (a b : ℂ) (ψ : Vec (m + 1)) :
    PauliPureTomo.inner (glue a b x y) ψ =
      conj a * PauliPureTomo.inner x (branchVec ψ false) +
      conj b * PauliPureTomo.inner y (branchVec ψ true) := by
  unfold PauliPureTomo.inner
  rw [p4_split]
  simp [glue, branchVec, Finset.mul_sum, mul_assoc]

-- Normalize the pair of overlaps when possible. If both vanish, any unit pair works.
private lemma p4_coeffs (u v : ℂ) :
    ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      Complex.normSq u + Complex.normSq v ≤ Complex.normSq (conj a * u + conj b * v) := by
  let w := Complex.normSq u + Complex.normSq v
  by_cases hw : 0 < w
  · let r : ℂ := (Real.sqrt w : ℂ)
    have hr : Complex.normSq r = w := by
      rw [show r = (Real.sqrt w : ℂ) from rfl, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hw.le]
    refine ⟨u / r, v / r, ?_, ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_div, hr, ← add_div]
      exact div_self hw.ne'
    · have he : conj (u / r) * u + conj (v / r) * v = (w : ℂ) / conj r := by
        rw [map_div₀, map_div₀, div_mul_eq_mul_div, div_mul_eq_mul_div,
          mul_comm (conj u), mul_comm (conj v), Complex.mul_conj, Complex.mul_conj,
          ← add_div, ← Complex.ofReal_add]
      rw [he, Complex.normSq_div, Complex.normSq_conj, hr, Complex.normSq_ofReal,
        mul_div_cancel_right₀ _ hw.ne']
  · refine ⟨1, 0, by simp, ?_⟩
    exact le_trans (le_of_not_gt hw) (Complex.normSq_nonneg _)

private lemma p8_normPhase (γ : ℝ) :
    Complex.normSq (Complex.exp (γ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma p8_rotate (z : ℂ) (γ : ℝ) :
    (z * Complex.exp (γ * Complex.I)).re = ‖z‖ * Real.cos (γ + z.arg) := by
  have he : z * Complex.exp (γ * Complex.I) =
      (‖z‖ : ℂ) * Complex.exp (↑(γ + z.arg) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm (Complex.exp (γ * Complex.I)),
      ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

private lemma p8_cross (u v : ℂ) (a b γ : ℝ) :
    (conj (a : ℂ) * u * conj (conj (Complex.exp (γ * Complex.I) * (b : ℂ)) * v)).re =
      a * ‖u‖ * (b * ‖v‖) * Real.cos (γ + (u * conj v).arg) := by
  have he : conj (a : ℂ) * u * conj (conj (Complex.exp (γ * Complex.I) * (b : ℂ)) * v) =
      ((a * b : ℝ) : ℂ) * ((u * conj v) * Complex.exp (γ * Complex.I)) := by
    rw [Complex.conj_ofReal, map_mul, starRingEnd_self_apply, Complex.ofReal_mul]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    p8_rotate, norm_mul, Complex.norm_conj]
  ring

private lemma p8_sq (u v : ℂ) (a b γ : ℝ) :
    Complex.normSq (conj (a : ℂ) * u + conj (Complex.exp (γ * Complex.I) * (b : ℂ)) * v)
    = (a * ‖u‖) ^ 2 + (b * ‖v‖) ^ 2 +
      2 * (a * ‖u‖) * (b * ‖v‖) * Real.cos (γ + (u * conj v).arg) := by
  rw [Complex.normSq_add, p8_cross, map_mul, map_mul, Complex.normSq_conj,
    Complex.normSq_conj, map_mul, p8_normPhase, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq u, Complex.normSq_eq_norm_sq v]
  ring

private lemma p8_formula {m : ℕ} (φ₀ φ₁ : Vec m) (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) :
    ∃ u v t₀ : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ^ 2 + v ^ 2 ≤ 1 ∧ ∀ θ γ : ℝ,
      Delta φ₀ φ₁ ψ θ γ ^ 2 = 2 - 2 * ((Real.cos θ * u) ^ 2 + (Real.sin θ * v) ^ 2 +
        2 * (Real.cos θ * u) * (Real.sin θ * v) * Real.cos (γ - t₀)) := by
  let U := PauliPureTomo.inner φ₀ (branchVec ψ false)
  let V := PauliPureTomo.inner φ₁ (branchVec ψ true)
  refine ⟨‖U‖, ‖V‖, -(U * conj V).arg, norm_nonneg _, norm_nonneg _, ?_, ?_⟩
  · obtain ⟨a,b,hab,h⟩ := p4_coeffs U V
    have hd := p4_dist _ _ (p4_glue_unit _ _ hφ₀ hφ₁ a b hab) hψ
    rw [fidelity, p4_glue_inner] at hd
    change dF _ _ ^ 2 = 2 - 2 * Complex.normSq (conj a * U + conj b * V) at hd
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    linarith only [hd, h, sq_nonneg (dF (glue a b φ₀ φ₁) ψ)]
  · intro θ γ
    have hχ : IsUnitVec (chi φ₀ φ₁ θ γ) := by
      apply p4_glue_unit _ _ hφ₀ hφ₁
      rw [map_mul, p8_normPhase, Complex.normSq_ofReal, Complex.normSq_ofReal, one_mul,
        ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
    rw [Delta, p4_dist _ _ hχ hψ, fidelity, chi, p4_glue_inner, p8_sq, sub_neg_eq_add]

namespace PaShape

lemma sqrtAux (C : ℝ) (hC : 0 ≤ C) (x y : ℝ) :
    Real.sqrt (C + x ^ 2) - Real.sqrt (C + y ^ 2) ≤ |x - y| := by
  apply sub_le_iff_le_add.mpr
  apply (Real.sqrt_le_left (by positivity)).mpr
  have hcross : (x - y) * y ≤ |x - y| * Real.sqrt (C + y ^ 2) := by
    calc
      _ ≤ |(x - y) * y| := le_abs_self _
      _ = |x - y| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (le_add_of_nonneg_left hC))
        (abs_nonneg _)
  rw [add_sq, sq_abs, Real.sq_sqrt (by positivity)]
  linarith only [hcross]

lemma sqrtDiff (C : ℝ) (hC : 0 ≤ C) (x y : ℝ) :
    |Real.sqrt (C + x ^ 2) - Real.sqrt (C + y ^ 2)| ≤ |x - y| := by
  exact abs_sub_le_iff.mpr ⟨sqrtAux C hC x y, by rw [abs_sub_comm x y]; exact sqrtAux C hC y x⟩

end PaShape

lemma paLip (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    LipschitzWith 1 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) := by
  have hform (t : ℝ) : A - B * Real.cos (t - t₀) =
      A - B + (Real.sqrt (2 * B) * Real.sin ((t - t₀) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hc := Real.cos_two_mul_eq_one_sub ((t - t₀) / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hc
    rw [hc]
    ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, hform]
  apply (PaShape.sqrtDiff (A - B) (sub_nonneg.mpr hBA) _ _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb : Real.sqrt (2 * B) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  calc
    _ ≤ 2 * |(x - t₀) / 2 - (y - t₀) / 2| :=
      mul_le_mul hb (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _) (by norm_num)
    _ = |x - y| := by
      rw [show (x - t₀) / 2 - (y - t₀) / 2 = (x - y) / 2 by ring, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring

namespace PaShape

lemma valley (g : ℝ → ℝ) (u w c : ℝ)
    (hw : 0 ≤ w) (hwπ : w ≤ Real.pi) (hu : u ≤ c) (hc : c ≤ u + Real.pi)
    (hg : ∀ x y : ℝ, |x - c| ≤ |y - c| → |y - c| ≤ Real.pi → g x ≤ g y) :
    IsValleyOn g (Set.Icc u (u + w)) := by
  have hbound (x : ℝ) (hx : x ∈ Set.Icc u (u + w)) : |x - c| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith only [hx.1, hc], by linarith only [hx.2, hu, hwπ]⟩
  refine ⟨min c (u + w), ⟨le_min hu (le_add_of_nonneg_right hw), min_le_right _ _⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    have hyc : y ≤ c := le_trans hy.2 (min_le_left _ _)
    apply hg y x _ (hbound x hx.1)
    rw [abs_of_nonpos (sub_nonpos.mpr hyc), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyc))]
    linarith only [hxy]
  · intro x hx y hy hxy
    rcases min_le_iff.mp (show min c (u + w) ≤ x from hx.2) with hcx | hend
    · apply hg x y _ (hbound y hy.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hcx), abs_of_nonneg (sub_nonneg.mpr (hcx.trans hxy))]
      linarith only [hxy]
    · exact le_of_eq (congrArg g (le_antisymm hxy (hy.1.2.trans hend)))

lemma cosRadial (c x y : ℝ) (hxy : |x - c| ≤ |y - c|) (hy : |y - c| ≤ Real.pi) :
    Real.cos (y - c) ≤ Real.cos (x - c) := by
  rw [← Real.cos_abs, ← Real.cos_abs (x - c)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy hxy

end PaShape

lemma paTurn (A B t₀ : ℝ) (hB0 : 0 ≤ B) :
    ∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsSingleTurnOn (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w)) := by
  intro u w hw hwπ
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2 * Real.pi by positivity) (u - t₀) (-Real.pi)
  rw [zsmul_eq_mul] at hn
  let c := t₀ + n * (2 * Real.pi)
  have hcos (t : ℝ) : Real.cos (t - c) = Real.cos (t - t₀) := by
    dsimp [c]
    rw [← sub_sub, Real.cos_sub_int_mul_two_pi]
  rcases le_total u c with huc | hcu
  · left
    apply PaShape.valley _ u w c hw hwπ huc (by dsimp [c]; linarith only [hn.1])
    intro x y hxy hy
    have h := PaShape.cosRadial c x y hxy hy
    rw [hcos, hcos] at h
    exact Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left h hB0) A)
  · right
    apply PaShape.valley _ u w (c + Real.pi) hw hwπ
      (by dsimp [c]; linarith only [hn.2]) (by linarith only [hcu])
    intro x y hxy hy
    have h := PaShape.cosRadial (c + Real.pi) x y hxy hy
    rw [← sub_sub y c Real.pi, ← sub_sub x c Real.pi, Real.cos_sub_pi, Real.cos_sub_pi,
      hcos, hcos, neg_le_neg_iff] at h
    exact neg_le_neg (Real.sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left h hB0) A))

namespace PaReg

open Real

private lemma bounds (d x : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (hx : |x| ≤ 2 * d) :
    |sin x| ≤ 2 * sin d ∧ 0 ≤ 1 - cos x ∧ 1 - cos x ≤ 4 * (1 - cos d) := by
  have hπ := Real.pi_pos
  have hsd := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith)
  have hsin : sin (2 * d) ≤ 2 * sin d := by
    rw [Real.sin_two_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.cos_le_one d) (by positivity : 0 ≤ 2 * sin d)
  obtain ⟨hxm, hxp⟩ := abs_le.mp hx
  have hs₁ := Real.monotoneOn_sin (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) (show 2 * d ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, hdπ⟩) hxp
  have hs₂ := Real.monotoneOn_sin (show -(2 * d) ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith, by linarith⟩) hxm
  rw [Real.sin_neg] at hs₂
  refine ⟨abs_le.mpr ⟨by linarith, hs₁.trans hsin⟩, sub_nonneg.mpr (Real.cos_le_one x), ?_⟩
  have hc := Real.antitoneOn_cos (show |x| ∈ Set.Icc 0 π from
    ⟨abs_nonneg _, by linarith⟩) (show 2 * d ∈ Set.Icc 0 π from
    ⟨by linarith, by linarith⟩) hx
  rw [Real.cos_abs, Real.cos_two_mul] at hc
  nlinarith [sq_nonneg (1 - cos d)]

private lemma osc_aux (A U V d S : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (f : ℝ → ℝ) (hf : ∀ t, f t = A + U * cos t + V * sin t)
    (h₁ : |f d - f 0| ≤ S) (h₂ : |f 0 - f (-d)| ≤ S) (h₃ : |f d - f (-d)| ≤ S)
    (x y : ℝ) (hx : |x| ≤ 2 * d) (hy : |y| ≤ 2 * d) :
    |f x - f y| ≤ 6 * S := by
  have hU : |U| * (1 - cos d) ≤ S := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one d)), ← abs_mul]
    refine abs_le.mpr ?_
    simp only [hf, Real.cos_zero, Real.sin_zero, Real.sin_neg, Real.cos_neg, abs_le] at h₁ h₂
    constructor <;> linarith
  have hV : |V| * sin d ≤ S / 2 := by
    rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hd
      (by linarith [Real.pi_pos])), ← abs_mul]
    refine abs_le.mpr ?_
    simp only [hf, Real.sin_neg, Real.cos_neg, abs_le] at h₃
    constructor <;> linarith
  obtain ⟨hsx, hcx, hcx'⟩ := bounds d x hd hdπ hx
  obtain ⟨hsy, hcy, hcy'⟩ := bounds d y hd hdπ hy
  have hC : |cos x - cos y| ≤ 4 * (1 - cos d) := by
    rw [abs_le]
    constructor <;> linarith
  have hS : |sin x - sin y| ≤ 4 * sin d := by
    rw [abs_le] at hsx hsy ⊢
    constructor <;> linarith
  rw [show f x - f y = U * (cos x - cos y) + V * (sin x - sin y) by
    rw [hf, hf]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hC (abs_nonneg U),
    mul_le_mul_of_nonneg_left hS (abs_nonneg V), hU, hV]

private lemma sample_sq {m M a b : ℝ} (hm : 0 ≤ m)
    (ha : m ≤ a ∧ a ≤ M) (hb : m ≤ b ∧ b ≤ M) :
    |a ^ 2 - b ^ 2| ≤ M ^ 2 - m ^ 2 := by
  have hM := hm.trans (ha.1.trans ha.2)
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub ((sq_le_sq₀ (hm.trans ha.1) hM).mpr ha.2)
           ((sq_le_sq₀ hm (hm.trans hb.1)).mpr hb.1),
    sub_le_sub ((sq_le_sq₀ (hm.trans hb.1) hM).mpr hb.2)
           ((sq_le_sq₀ hm (hm.trans ha.1)).mpr ha.1)⟩

private lemma osc_sqrt (A U V d : ℝ) (hd : 0 ≤ d) (hdπ : 2 * d ≤ π / 2)
    (f : ℝ → ℝ) (hn : ∀ t, 0 ≤ f t) (hf : ∀ t, f t ^ 2 = A + U * cos t + V * sin t)
    (x y : ℝ) (hx : |x| ≤ 2 * d) (hy : |y| ≤ 2 * d) :
    f x - f y ≤ 16 * (max (max (f (-d)) (f 0)) (f d) - min (min (f (-d)) (f 0)) (f d)) := by
  let m := min (min (f (-d)) (f 0)) (f d)
  let M := max (max (f (-d)) (f 0)) (f d)
  have hm : 0 ≤ m := le_min (le_min (hn _) (hn _)) (hn _)
  have h₁ : m ≤ f (-d) ∧ f (-d) ≤ M :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have h₂ : m ≤ f 0 ∧ f 0 ≤ M :=
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  have h₃ : m ≤ f d ∧ f d ≤ M := ⟨min_le_right _ _, le_max_right _ _⟩
  have hD : 0 ≤ M - m := sub_nonneg.mpr (h₃.1.trans h₃.2)
  change f x - f y ≤ 16 * (M - m)
  by_cases he : f x ≤ f y
  · exact (sub_nonpos.mpr he).trans (by positivity)
  have hmax : ∃ z, |z| ≤ 2 * d ∧ M = f z := by
    rcases max_choice (max (f (-d)) (f 0)) (f d) with h | h
    · rcases max_choice (f (-d)) (f 0) with h' | h'
      · exact ⟨-d, by rw [abs_neg, abs_of_nonneg hd]; linarith, h.trans h'⟩
      · exact ⟨0, by rw [abs_zero]; linarith, h.trans h'⟩
    · exact ⟨d, by rw [abs_of_nonneg hd]; linarith, h⟩
  obtain ⟨z, hz, hxz, hMz⟩ : ∃ z, |z| ≤ 2 * d ∧ f x ≤ f z ∧ M ≤ f z := by
    rcases le_total M (f x) with h | h
    · exact ⟨x, hx, le_rfl, h⟩
    obtain ⟨z, hz, hM⟩ := hmax
    exact ⟨z, hz, h.trans hM.le, hM.le⟩
  have hyz := (lt_of_not_ge he).trans_le hxz
  have hzpos := (hn y).trans_lt hyz
  have hsq := osc_aux A U V d (M ^ 2 - m ^ 2) hd hdπ (fun t => f t ^ 2) hf
    (sample_sq hm h₃ h₂) (sample_sq hm h₂ h₁) (sample_sq hm h₃ h₁) z y hz hy
  apply le_of_mul_le_mul_right _ hzpos
  calc
    (f x - f y) * f z ≤ (f z - f y) * f z :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hxz _) hzpos.le
    _ ≤ f z ^ 2 - f y ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hyz.le) (hn y)]
    _ ≤ 6 * (M ^ 2 - m ^ 2) := (le_abs_self _).trans hsq
    _ ≤ 16 * (M - m) * f z := by
      have hsum : 6 * (M + m) ≤ 16 * f z := by linarith only [hD, hMz, hm]
      linarith only [mul_le_mul_of_nonneg_left hsum hD]

end PaReg

lemma paReg (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) :
    ∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsRegularizedOn 16 (fun t => Real.sqrt (A - B * Real.cos (t - t₀)))
        (Set.Icc u (u + w)) := by
  intro u w _ hw v h hh hsub a ha b hb
  have hv := (hsub (show v ∈ Set.Icc v (v + h) from ⟨le_rfl, by linarith⟩)).1
  have hv' := (hsub (show v + h ∈ Set.Icc v (v + h) from ⟨by linarith, le_rfl⟩)).2
  let c := v + h / 2
  let g (t : ℝ) := Real.sqrt (A - B * Real.cos (t - t₀))
  have hg (t : ℝ) : g (c + t) ^ 2 =
      A + (-B * Real.cos (c - t₀)) * Real.cos t + (B * Real.sin (c - t₀)) * Real.sin t := by
    have hnonneg : 0 ≤ A - B * Real.cos (c + t - t₀) := by
      have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one (c + t - t₀)) hB0
      linarith
    unfold g
    rw [Real.sq_sqrt hnonneg, show c + t - t₀ = (c - t₀) + t by ring, Real.cos_add]
    ring
  have hdist (t : ℝ) (ht : t ∈ Set.Icc v (v + h)) : |t - c| ≤ 2 * (h / 4) := by
    dsimp [c]
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ho := PaReg.osc_sqrt A (-B * Real.cos (c - t₀)) (B * Real.sin (c - t₀))
    (h / 4) (by linarith) (by linarith) (fun t => g (c + t))
    (fun _ => Real.sqrt_nonneg _) hg (a - c) (b - c) (hdist a ha) (hdist b hb)
  rw [add_sub_cancel, add_sub_cancel, add_zero, show c + -(h / 4) = v + h / 4 by
    unfold c; ring, show c + h / 4 = v + 3 * h / 4 by unfold c; ring] at ho
  exact ho


namespace ThetaProfile
open Real

lemma phase (t : ℝ) : ∃ γ ∈ Set.Icc 0 (2 * π), cos (γ - t) = 1 := by
  let a := t / (2 * π)
  have hp : 0 < 2 * π := by positivity
  refine ⟨Int.fract a * (2 * π), ⟨mul_nonneg (Int.fract_nonneg a) hp.le,
    (mul_le_of_le_one_left hp.le (Int.fract_lt_one a).le)⟩, ?_⟩
  have he : Int.fract a * (2 * π) - t = 0 - (⌊a⌋ : ℝ) * (2 * π) := by
    rw [Int.fract, sub_mul, show a * (2 * π) = t from div_mul_cancel₀ _ hp.ne']
    ring
  rw [he, cos_sub_int_mul_two_pi, cos_zero]

lemma polar (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ c ∈ Set.Icc 0 (π/2), ∃ r : ℝ, u = r * cos c ∧ v = r * sin c := by
  let r := √(u^2 + v^2)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hs : r^2 = u^2 + v^2 := sq_sqrt (by positivity)
  rcases hr.eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, by positivity⟩, 0, by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg u]⟩
  have hu' : 0 ≤ u / r := div_nonneg hu h.le
  have hu1 : u / r ≤ 1 := (div_le_one h).mpr (by nlinarith [sq_nonneg v])
  refine ⟨arccos (u / r), ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr hu'⟩, r, ?_, ?_⟩
  · rw [cos_arccos (by linarith) hu1, mul_div_cancel₀ _ h.ne']
  · rw [sin_arccos]
    have he : 1 - (u / r)^2 = (v / r)^2 := by field_simp; linarith
    rw [he, sqrt_sq (by positivity), mul_div_cancel₀ _ h.ne']

lemma align {m : ℕ} (φ₀ φ₁ : Vec m) (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) :
    ∃ c ∈ Set.Icc 0 (π/2), ∃ B : ℝ, 0 ≤ B ∧ B ≤ 1 ∧
      ∀ θ ∈ Set.Icc 0 (π/2), fInf φ₀ φ₁ ψ θ = √(2 - B - B * cos (2*θ - 2*c)) := by
  obtain ⟨u,v,t,hu,hv,huv,hsq⟩ := p8_formula φ₀ φ₁ hφ₀ hφ₁ ψ hψ
  obtain ⟨c,hc,r,hur,hvr⟩ := polar u v hu hv
  obtain ⟨γ,hγ,hph⟩ := phase t
  refine ⟨c,hc,r^2,sq_nonneg _,?_,?_⟩
  · rw [hur,hvr] at huv
    nlinarith only [huv,congrArg (fun x : ℝ => r^2 * x) (sin_sq_add_cos_sq c)]
  intro θ hθ
  have hx : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos],hθ.2⟩
  have hy := sin_nonneg_of_nonneg_of_le_pi hθ.1 (show θ ≤ π by linarith [hθ.2,pi_pos])
  have hm : IsLeast ((fun y => Delta φ₀ φ₁ ψ θ y) '' Set.Icc 0 (2 * π))
      (Delta φ₀ φ₁ ψ θ γ) := by
    refine ⟨⟨γ,hγ,rfl⟩, ?_⟩
    rintro _ ⟨y,_,rfl⟩
    have he : Delta φ₀ φ₁ ψ θ γ ^ 2 ≤ Delta φ₀ φ₁ ψ θ y ^ 2 := by
      rw [hsq,hsq,hph]
      have hterm : 0 ≤ 2 * (cos θ * u) * (sin θ * v) := by positivity
      linarith only [mul_le_mul_of_nonneg_left (cos_le_one (y-t)) hterm]
    exact le_of_sq_le_sq he (sqrt_nonneg _)
  unfold fInf
  rw [hm.csInf_eq, ← Real.sqrt_sq (show 0 ≤ Delta φ₀ φ₁ ψ θ γ from sqrt_nonneg _),
     hsq,hph,hur,hvr, ← mul_sub, cos_two_mul,cos_sub]
  congr 1
  ring

lemma properties (c B : ℝ) (hc : c ∈ Set.Icc 0 (π/2)) (hb : 0 ≤ B) (hb1 : B ≤ 1)
    (f : ℝ → ℝ) (hf : ∀ θ ∈ Set.Icc 0 (π/2), f θ = √(2 - B - B * cos (2*θ - 2*c))) :
    IsValleyOn f (Set.Icc 0 (π/2)) ∧ LipschitzOnWith 2 f (Set.Icc 0 (π/2)) ∧
    IsRegularizedOn 16 f (Set.Icc 0 (π/2)) := by
  let g := fun t => √(2 - B - B * cos (t - 2*c))
  have rad (x y : ℝ) (hx : x ∈ Set.Icc 0 (π/2)) (hy : y ∈ Set.Icc 0 (π/2))
      (h : |2*x - 2*c| ≤ |2*y - 2*c|) : f x ≤ f y := by
    rw [hf x hx,hf y hy]
    have hp : |2*y - 2*c| ≤ π :=
      abs_le.mpr ⟨by linarith [hy.1,hc.2],by linarith [hy.2,hc.1]⟩
    exact sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (PaShape.cosRadial _ _ _ h hp) hb) _)
  refine ⟨⟨c,hc,?_,?_⟩,?_,?_⟩
  · intro x hx y hy hxy
    apply rad y x hy.1 hx.1
    have h : y ≤ c := hy.2
    rw [abs_of_nonpos (by linarith : 2*y - 2*c ≤ 0), abs_of_nonpos (by linarith : 2*x - 2*c ≤ 0)]
    linarith
  · intro x hx y hy hxy
    apply rad x y hx.1 hy.1
    have h : c ≤ x := hx.2
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*x - 2*c), abs_of_nonneg (by linarith : 0 ≤ 2*y - 2*c)]
    linarith
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hf x hx,hf y hy]
    have h := (paLip (2-B) B (2*c) (by linarith) hb hb1).dist_le_mul (2*x) (2*y)
    rw [Real.dist_eq (2*x) (2*y), ← mul_sub 2 x y, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_ofNat, Real.dist_eq] using h
  · intro u w hw sub a ha b hb'
    have hu := sub (Set.left_mem_Icc.mpr (le_add_of_nonneg_right hw))
    have he := sub (Set.right_mem_Icc.mpr (le_add_of_nonneg_right hw))
    have hreg : IsRegularizedOn 16 g (Set.Icc (2*u) (2*u+2*w)) :=
      paReg (2-B) B (2*c) (by linarith) hb (2*u) (2*w) (by linarith) (by linarith [hu.1,he.2])
    have h := hreg (2*u) (2*w) (by linarith) Set.Subset.rfl
      (2*a) ⟨by linarith [ha.1],by linarith [ha.2]⟩ (2*b) ⟨by linarith [hb'.1],by linarith [hb'.2]⟩
    have hq (t : ℝ) (ht : t ∈ Set.Icc u (u+w)) : g (2*t) = f t := (hf t (sub ht)).symm
    unfold osc3 at h
    rw [hq a ha,hq b hb', show 2*u + 2*w/4 = 2*(u+w/4) by ring,
      show 2*u + 2*w/2 = 2*(u+w/2) by ring, show 2*u + 3*(2*w)/4 = 2*(u+3*w/4) by ring,
      hq (u+w/4) ⟨by linarith,by linarith⟩, hq (u+w/2) ⟨by linarith,by linarith⟩,
      hq (u+3*w/4) ⟨by linarith,by linarith⟩] at h
    exact h
end ThetaProfile

theorem solution {m : ℕ} (φ₀ φ₁ : Vec m) (hφ₀ : IsUnitVec φ₀) (hφ₁ : IsUnitVec φ₁)
    (ψ : Vec (m + 1)) (hψ : IsUnitVec ψ) :
    IsValleyOn (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) ∧
    LipschitzOnWith 2 (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) ∧
    IsRegularizedOn 16 (fInf φ₀ φ₁ ψ) (Set.Icc 0 (Real.pi / 2)) := by
  obtain ⟨c,hc,B,hB,hB',hf⟩ := ThetaProfile.align φ₀ φ₁ hφ₀ hφ₁ ψ hψ
  exact ThetaProfile.properties c B hc hB hB' _ hf
