-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T23:25:51.837556+00:00
-- url     : https://prove2.me/submissions/4df4229f-4fb1-4c0b-8708-e039212887c1

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
import Theorems.hex_24.hex_0f.Thm_QAlgorithms_OptimalQLSPPaper_lemma_11
import Theorems.hex_c8.hex_50.Thm_QAlgorithms_OptimalQLSPPaper_lemma_13


-- ===== L12/A =====
section

/-! # Lemma 12, part A: row-structured operators on `Fin R → Fin D` -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ}

/-- `⊗_i L_i` on `Fin R → Fin D`. -/
def ptens (L : Fin R → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin R → Fin D) (Fin R → Fin D) ℂ :=
  Matrix.of fun h g => ∏ i, L i (h i) (g i)

theorem ptens_mul (L L' : Fin R → Matrix (Fin D) (Fin D) ℂ) :
    ptens L * ptens L' = ptens (fun i => L i * L' i) := by
  ext h g
  simp only [ptens, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]

theorem ptens_one : ptens (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) = (1 : Matrix (Fin R → Fin D) _ ℂ) := by
  ext h g
  simp only [ptens, Matrix.of_apply, Matrix.one_apply]
  by_cases hg : h = g
  · subst hg; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    rw [if_neg hg]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem ptens_herm (L : Fin R → Matrix (Fin D) (Fin D) ℂ) :
    (ptens L)ᴴ = ptens (fun i => (L i)ᴴ) := by
  ext h g
  simp [ptens, Matrix.conjTranspose_apply, star_prod]

theorem ptens_update_sub (L : Fin R → Matrix (Fin D) (Fin D) ℂ) (i : Fin R)
    (A A' : Matrix (Fin D) (Fin D) ℂ) :
    ptens (Function.update L i A) - ptens (Function.update L i A') =
      ptens (Function.update L i (A - A')) := by
  ext h g
  simp only [ptens, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∀ B : Matrix (Fin D) (Fin D) ℂ,
      ∏ x ∈ Finset.univ.erase i, Function.update L i B x (h x) (g x) =
      ∏ x ∈ Finset.univ.erase i, L x (h x) (g x) := by
    intro B
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, this, this]
  simp only [Function.update_self, Matrix.sub_apply]
  ring

/-- Row sums of `ptens`. -/
theorem ptens_rowsum (L : Fin R → Matrix (Fin D) (Fin D) ℂ) (h : Fin R → Fin D) :
    ∑ g, ptens L h g = ∏ i, ∑ a, L i (h i) a := by
  simp only [ptens, Matrix.of_apply]
  rw [Finset.prod_univ_sum]; simp

/-! ### Acting on the first factor of a product register -/

variable {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q]

/-- `X ⊗ 1_Q`. -/
def hAct (X : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) : EuclideanSpace ℂ (α × Q) :=
  WithLp.toLp 2 fun p => ∑ g, X p.1 g * Φ (g, p.2)

theorem hAct_mul (X Y : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) :
    hAct (X * Y) Φ = hAct X (hAct Y Φ) := by
  ext ⟨h, q⟩
  simp only [hAct, PiLp.toLp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)); ring

theorem hAct_one (Φ : EuclideanSpace ℂ (α × Q)) : hAct (1 : Matrix α α ℂ) Φ = Φ := by
  ext ⟨h, q⟩; simp [hAct, Matrix.one_apply]

theorem hAct_sub (X : Matrix α α ℂ) (Φ Φ' : EuclideanSpace ℂ (α × Q)) :
    hAct X (Φ - Φ') = hAct X Φ - hAct X Φ' := by
  ext ⟨h, q⟩; simp [hAct, mul_sub, Finset.sum_sub_distrib]

theorem hAct_matsub (X Y : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) :
    hAct (X - Y) Φ = hAct X Φ - hAct Y Φ := by
  ext ⟨h, q⟩; simp [hAct, sub_mul, Finset.sum_sub_distrib]

/-- Slice-wise operator bound. -/
theorem hAct_bound (X : Matrix α α ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hX : ∀ v : EuclideanSpace ℂ α, ‖WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)‖ ≤ c * ‖v‖)
    (Φ : EuclideanSpace ℂ (α × Q)) : ‖hAct X Φ‖ ≤ c * ‖Φ‖ := by
  have hsq : ∀ v : EuclideanSpace ℂ α,
      ∑ a, ‖(X *ᵥ WithLp.ofLp v) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    intro v
    have h1 := hX v
    have h2 : ‖WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)‖ ^ 2 ≤ (c * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  have key : ‖hAct X Φ‖ ^ 2 ≤ (c * ‖Φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have := hsq (WithLp.toLp 2 fun g => Φ (g, q))
    simpa [hAct, Matrix.mulVec, dotProduct] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp key

/-! ### Lifting a one-row bound -/

theorem ptens_update_one_apply (i : Fin R) (K : Matrix (Fin D) (Fin D) ℂ) (h g : Fin R → Fin D) :
    ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) h g =
      if (∀ k, k ≠ i → h k = g k) then K (h i) (g i) else 0 := by
  simp only [ptens, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  split_ifs with hh
  · rw [Finset.prod_eq_one, mul_one]
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), hh k (Finset.ne_of_mem_erase hk),
      Matrix.one_apply_eq]
  · push Not at hh
    obtain ⟨k, hk, hne⟩ := hh
    rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩), mul_zero]
    rw [Function.update_of_ne hk, Matrix.one_apply_ne hne]

theorem row_bound (i : Fin R) (K : Matrix (Fin D) (Fin D) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hK : ∀ v : EuclideanSpace ℂ (Fin D), ‖WithLp.toLp 2 (K *ᵥ WithLp.ofLp v)‖ ≤ c * ‖v‖)
    (v : EuclideanSpace ℂ (Fin R → Fin D)) :
    ‖WithLp.toLp 2 (ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *ᵥ
      WithLp.ofLp v)‖ ≤ c * ‖v‖ := by
  set e := Equiv.piSplitAt i (fun _ : Fin R => Fin D)
  set Φ : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D)) := WithLp.toLp 2 fun p => v (e.symm p)
  have hnorm : ∀ w : EuclideanSpace ℂ (Fin R → Fin D),
      ‖w‖ = ‖(WithLp.toLp 2 fun p => w (e.symm p) : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D)))‖ := by
    intro w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  have hact : (WithLp.toLp 2 fun p => (ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *ᵥ
      WithLp.ofLp v) (e.symm p) : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D))) = hAct K Φ := by
    ext ⟨a, r⟩
    simp only [hAct, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ptens_update_one_apply, Φ]
    rw [← Fintype.sum_equiv e.symm (fun p => (if ∀ k, k ≠ i → e.symm (a, r) k = e.symm p k then
        K (e.symm (a, r) i) (e.symm p i) else 0) * v (e.symm p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single r]
    · rw [if_pos]
      · simp [e, Equiv.piSplitAt]
      · intro k hk; simp [e, Equiv.piSplitAt, hk]
    · intro r' _ hr'
      rw [if_neg, zero_mul]
      intro hall
      apply hr'
      funext ⟨k, hk⟩
      have := hall k hk
      simp [e, Equiv.piSplitAt, hk] at this
      exact this.symm
    · simp
  rw [hnorm, hact, hnorm v]
  exact hAct_bound K c hc hK Φ

end L12

end
end


-- ===== L12/B =====
section

/-! # Lemma 12, part B: one-row matrices and bounds -/

open Matrix

noncomputable section

namespace L12

variable {D : ℕ}

/-- `mact`. -/
def mv {ι : Type*} [Fintype ι] (K : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (K *ᵥ WithLp.ofLp v)

theorem mv_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A + B) v = mv A v + mv B v := by
  ext a; simp [mv, Matrix.add_mulVec]

theorem mv_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A - B) v = mv A v - mv B v := by
  ext a; simp [mv, Matrix.sub_mulVec]

theorem mv_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (c • A) v = c • mv A v := by
  ext a; simp [mv, Matrix.smul_mulVec]

theorem mv_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A * B) v = mv A (mv B v) := by
  ext a; simp [mv, Matrix.mulVec_mulVec]

theorem mv_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    mv (1 : Matrix ι ι ℂ) v = v := by
  ext a; simp [mv]

variable (D)

def Pu : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun _ _ => (D : ℂ)⁻¹

def Ej (j : Fin D) : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (Pi.single j 1)

def zM : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun a => if D / 2 ≤ a.val then -1 else 1

def gM (s : ℝ) : Matrix (Fin D) (Fin D) ℂ := (s : ℂ) • 1 - ((s - 1 : ℝ) : ℂ) • Pu D

def giM (s : ℝ) : Matrix (Fin D) (Fin D) ℂ := ((s⁻¹ : ℝ) : ℂ) • 1 + ((1 - s⁻¹ : ℝ) : ℂ) • Pu D

variable {D}

theorem Pu_mul_Pu (hD : 0 < D) : Pu D * Pu D = Pu D := by
  ext a b
  simp only [Pu, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

theorem lin_mul (hD : 0 < D) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin D) (Fin D) ℂ) + b • Pu D) * (c • 1 + d • Pu D) =
      (a * c) • 1 + (a * d + b * c + b * d) • Pu D := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Pu_mul_Pu hD, smul_smul]
  module

theorem gM_eq (s : ℝ) : gM D s = (s : ℂ) • 1 + (-((s - 1 : ℝ) : ℂ)) • Pu D := by
  rw [gM, neg_smul, sub_eq_add_neg]

theorem gM_giM (hD : 0 < D) (s : ℝ) (hs : 0 < s) : gM D s * giM D s = 1 := by
  rw [gM_eq, giM, lin_mul hD]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
  have e2 : (s : ℂ) * ((1 - s⁻¹ : ℝ) : ℂ) + -((s - 1 : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) +
      -((s - 1 : ℝ) : ℂ) * ((1 - s⁻¹ : ℝ) : ℂ) = 0 := by push_cast; field_simp; ring
  rw [e1, e2, one_smul, zero_smul, add_zero]

theorem giM_gM (hD : 0 < D) (s : ℝ) (hs : 0 < s) : giM D s * gM D s = 1 := by
  rw [gM_eq, giM, lin_mul hD]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by push_cast; field_simp
  have e2 : ((s⁻¹ : ℝ) : ℂ) * -((s - 1 : ℝ) : ℂ) + ((1 - s⁻¹ : ℝ) : ℂ) * (s : ℂ) +
      ((1 - s⁻¹ : ℝ) : ℂ) * -((s - 1 : ℝ) : ℂ) = 0 := by push_cast; field_simp; ring
  rw [e1, e2, one_smul, zero_smul, add_zero]

theorem giM_herm (s : ℝ) : (giM D s)ᴴ = giM D s := by
  ext a b
  by_cases h : a = b
  · subst h; simp [giM, Pu, Matrix.conjTranspose_apply, Complex.conj_ofReal, map_inv₀]
  · have h' : b ≠ a := Ne.symm h
    simp [giM, Pu, Matrix.conjTranspose_apply, Matrix.one_apply, h, h', map_inv₀]

theorem gM_rowsum (hD : 0 < D) (s : ℝ) (x : Fin D) : ∑ a, gM D s x a = 1 := by
  simp only [gM, Pu, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast; field_simp; ring

theorem Ej_mulVec (j : Fin D) (w : Fin D → ℂ) : Ej D j *ᵥ w = Pi.single j (w j) := by
  funext b
  rw [Ej, Matrix.mulVec_diagonal]
  by_cases h : b = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem Pu_mulVec (w : Fin D → ℂ) : Pu D *ᵥ w = fun _ => (D : ℂ)⁻¹ * ∑ b, w b := by
  funext a; simp [Pu, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-! ### Norm facts -/

theorem norm_sq_sum (v : EuclideanSpace ℂ (Fin D)) : ‖v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

theorem cs_sum (v : EuclideanSpace ℂ (Fin D)) : ‖∑ a, v a‖ ^ 2 ≤ D * ‖v‖ ^ 2 := by
  rw [norm_sq_sum]
  calc ‖∑ a, v a‖ ^ 2 ≤ (∑ a, ‖v a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.univ : Finset (Fin D)).card * ∑ a, ‖v a‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = D * ∑ a, ‖v a‖ ^ 2 := by simp

theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) (hx : 0 ≤ x) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy two_ne_zero).mp h

theorem Pu_bound (hD : 0 < D) (v : EuclideanSpace ℂ (Fin D)) : ‖mv (Pu D) v‖ ≤ ‖v‖ := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine le_of_sq (norm_nonneg _) ?_ (norm_nonneg _)
  rw [norm_sq_sum]
  have : ∀ a, ‖(mv (Pu D) v) a‖ ^ 2 = ‖∑ b, v b‖ ^ 2 / D ^ 2 := by
    intro a
    simp only [mv, Pu, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum,
      norm_mul, norm_inv, Complex.norm_natCast]
    field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := cs_sum v
  rw [show (D : ℝ) * (‖∑ b, v b‖ ^ 2 / D ^ 2) = ‖∑ b, v b‖ ^ 2 / D by field_simp]
  rw [div_le_iff₀ hDr]; linarith

theorem PuEj_bound (hD : 0 < D) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (Pu D * Ej D j) v‖ ≤ ‖v‖ / Real.sqrt D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDr.le
  refine le_of_sq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ (norm_nonneg _)
  rw [div_pow, hsq, norm_sq_sum]
  have : ∀ a, ‖(mv (Pu D * Ej D j) v) a‖ ^ 2 = ‖v j‖ ^ 2 / D ^ 2 := by
    intro a
    simp only [mv, PiLp.toLp_apply, ← Matrix.mulVec_mulVec, Ej_mulVec, Pu_mulVec]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp [norm_mul]; field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hj : ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_sum]
    exact Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [show (D : ℝ) * (‖v j‖ ^ 2 / D ^ 2) = ‖v j‖ ^ 2 / D by field_simp]
  exact div_le_div_of_nonneg_right hj hDr.le

theorem EjPu_bound (hD : 0 < D) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (Ej D j * Pu D) v‖ ≤ ‖v‖ / Real.sqrt D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDr.le
  refine le_of_sq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ (norm_nonneg _)
  rw [div_pow, hsq, norm_sq_sum]
  have : ∀ a, ‖(mv (Ej D j * Pu D) v) a‖ ^ 2 = if a = j then ‖∑ b, v b‖ ^ 2 / D ^ 2 else 0 := by
    intro a
    simp only [mv, PiLp.toLp_apply, ← Matrix.mulVec_mulVec, Ej_mulVec, Pu_mulVec]
    by_cases h : a = j
    · subst h; simp [norm_mul]; field_simp
    · simp [Pi.single_apply, h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := cs_sum v
  rw [div_le_iff₀ (by positivity)]
  calc ‖∑ b, v b‖ ^ 2 ≤ D * ‖v‖ ^ 2 := this
    _ ≤ ‖v‖ ^ 2 / D * D ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hDr]; nlinarith [sq_nonneg ‖v‖]

theorem zM_bound (v : EuclideanSpace ℂ (Fin D)) : ‖mv (zM D) v‖ ≤ ‖v‖ := by
  refine le_of_sq (norm_nonneg _) ?_ (norm_nonneg _)
  rw [norm_sq_sum, norm_sq_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun a _ => ?_))
  simp only [mv, zM, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem giM_bound (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (giM D s) v‖ ≤ ‖v‖ := by
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : 0 ≤ 1 - s⁻¹ := by have := inv_le_one_of_one_le₀ hs; linarith
  rw [giM, mv_add, mv_smul, mv_smul, mv_one]
  calc _ ≤ ‖((s⁻¹ : ℝ) : ℂ) • v‖ + ‖((1 - s⁻¹ : ℝ) : ℂ) • mv (Pu D) v‖ := norm_add_le _ _
    _ ≤ s⁻¹ * ‖v‖ + (1 - s⁻¹) * ‖v‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
          Real.norm_of_nonneg h1]
        gcongr; exact Pu_bound hD v
    _ = ‖v‖ := by ring

/-- `P z P = 0` for even `D`. -/
theorem Pu_zM_Pu (hD : 0 < D) (heven : Even D) : Pu D * zM D * Pu D = 0 := by
  obtain ⟨m, hm⟩ := heven
  have hsum : ∑ a : Fin D, (if D / 2 ≤ a.val then (-1 : ℂ) else 1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if D / 2 ≤ k then (-1 : ℂ) else 1)]
    have hD2 : D / 2 = m := by omega
    rw [hD2, hm, Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range m, (if m ≤ k then (-1 : ℂ) else 1) = m := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
      · simp
      · intro k hk; rw [if_neg (by simp at hk; omega)]
    have e2 : ∑ k ∈ Finset.range m, (if m ≤ m + k then (-1 : ℂ) else 1) = -m := by
      simp
    rw [e1, e2]; ring
  ext a b
  simp only [Pu, zM, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ i : Fin D, (if D / 2 ≤ i.val then (D : ℂ)⁻¹ * -1 else (D : ℂ)⁻¹ * 1) =
      (D : ℂ)⁻¹ * (if D / 2 ≤ i.val then -1 else 1) := by intro i; split_ifs <;> rfl
  simp only [e]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_zero, zero_mul]

theorem Delta_eq (hD : 0 < D) (s : ℝ) (hs : 0 < s) (j : Fin D) :
    gM D s * Ej D j * giM D s - Ej D j =
      (-((s - 1 : ℝ) : ℂ)) • ((Pu D * Ej D j - Ej D j * Pu D) * giM D s) := by
  have h1 : Ej D j = Ej D j * gM D s * giM D s := by rw [Matrix.mul_assoc, gM_giM hD s hs, Matrix.mul_one]
  conv_lhs => rw [show gM D s * Ej D j * giM D s - Ej D j =
    (gM D s * Ej D j - Ej D j * gM D s) * giM D s by
      rw [Matrix.sub_mul]; conv_rhs => rw [← h1]]
  rw [gM]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub]
  module

theorem Delta_bound (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (gM D s * Ej D j * giM D s - Ej D j) v‖ ≤ 2 * (s - 1) / Real.sqrt D * ‖v‖ := by
  rw [Delta_eq hD s (by linarith) j, mv_smul, mv_mul, mv_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  set w := mv (giM D s) v
  have hw : ‖w‖ ≤ ‖v‖ := giM_bound hD s hs v
  have h1 := PuEj_bound hD j w
  have h2 := EjPu_bound hD j w
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  calc (s - 1) * ‖mv (Pu D * Ej D j) w - mv (Ej D j * Pu D) w‖
      ≤ (s - 1) * (‖w‖ / Real.sqrt D + ‖w‖ / Real.sqrt D) := by
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by linarith)
    _ ≤ (s - 1) * (‖v‖ / Real.sqrt D + ‖v‖ / Real.sqrt D) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        gcongr
    _ = 2 * (s - 1) / Real.sqrt D * ‖v‖ := by ring

theorem Kout_bound (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (giM D s * zM D * giM D s) v‖ ≤ 2 / s * ‖v‖ := by
  have hs0 : 0 < s := by linarith
  set a : ℝ := s⁻¹
  set b : ℝ := 1 - s⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hs0.le
  have hb : 0 ≤ b := by have := inv_le_one_of_one_le₀ hs; simp only [b]; linarith
  have hexp : giM D s * zM D * giM D s =
      ((a * a : ℝ) : ℂ) • zM D + ((a * b : ℝ) : ℂ) • (Pu D * zM D + zM D * Pu D) := by
    have hPzP := Pu_zM_Pu hD heven
    simp only [giM, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hPzP, smul_zero, smul_smul, Matrix.mul_assoc]
    simp only [a, b]
    module
  rw [hexp, mv_add, mv_smul, mv_smul, mv_add, mv_mul, mv_mul]
  have hz := zM_bound (D := D)
  have hP := Pu_bound hD
  calc _ ≤ ‖((a * a : ℝ) : ℂ) • mv (zM D) v‖ +
        ‖((a * b : ℝ) : ℂ) • (mv (Pu D) (mv (zM D) v) + mv (zM D) (mv (Pu D) v))‖ := norm_add_le _ _
    _ ≤ (a * a) * ‖v‖ + (a * b) * (‖v‖ + ‖v‖) := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ha ha), Real.norm_of_nonneg (mul_nonneg ha hb)]
        gcongr
        · exact hz v
        · exact (norm_add_le _ _).trans (add_le_add ((hP _).trans (hz v)) ((hz _).trans (hP v)))
    _ ≤ 2 / s * ‖v‖ := by
        have : a * a + a * b * 2 ≤ 2 / s := by
          simp only [a, b]; field_simp; nlinarith
        nlinarith [norm_nonneg v]

end L12

end
end


-- ===== L12/C =====
section

/-! # Lemma 12, part C: the one-query progress bound -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

abbrev Hs (R D : ℕ) := Fin R → Fin D
abbrev Qr (R D : ℕ) (W : Type) := ((Fin R × Fin D) × Bool) × W

/-- The input string of `h`. -/
def yIn (h : Hs R D) : Fin R × Fin D → Bool := fun p => decide (h p.1 = p.2)

/-- Flip the answer bit. -/
def flipQ (q : Qr R D W) : Qr R D W := ((q.1.1, !q.1.2), q.2)

theorem flipQ_invol : Function.Involutive (flipQ (R := R) (D := D) (W := W)) := by
  intro q; simp [flipQ]

def flipQe : Equiv.Perm (Qr R D W) := Function.Involutive.toPerm _ flipQ_invol

/-- The oracle on the joint register. -/
def oAct (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => if p.1 p.2.1.1.1 = p.2.1.1.2 then Φ (p.1, flipQ p.2) else Φ p

/-- Column at `q`. -/
def col (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) (q : Qr R D W) : EuclideanSpace ℂ (Hs R D) :=
  WithLp.toLp 2 fun h => Φ (h, q)

theorem norm_sq_cols (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    ‖Φ‖ ^ 2 = ∑ q, ‖col Φ q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem oAct_norm (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : ‖oAct Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  let σ : Equiv.Perm (Qr R D W) :=
    { toFun := fun q => if h q.1.1.1 = q.1.1.2 then flipQ q else q
      invFun := fun q => if h q.1.1.1 = q.1.1.2 then flipQ q else q
      left_inv := fun q => by by_cases hq : h q.1.1.1 = q.1.1.2 <;> simp [hq, flipQ]
      right_inv := fun q => by by_cases hq : h q.1.1.1 = q.1.1.2 <;> simp [hq, flipQ] }
  refine Fintype.sum_equiv σ _ _ (fun q => ?_)
  simp only [oAct, PiLp.toLp_apply, σ, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- `E_{i,j}` on inputs: the diagonal `[h_i = j]`. -/
def Eij (i : Fin R) (j : Fin D) : Matrix (Hs R D) (Hs R D) ℂ :=
  ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i (Ej D j))

theorem Eij_mulVec (i : Fin R) (j : Fin D) (v : Hs R D → ℂ) (h : Hs R D) :
    (Eij i j *ᵥ v) h = if h i = j then v h else 0 := by
  simp only [Eij, Matrix.mulVec, dotProduct, ptens_update_one_apply]
  rw [Finset.sum_eq_single h]
  · simp only [Ej, Matrix.diagonal_apply_eq, Pi.single_apply]
    split_ifs <;> simp_all
  · intro g _ hg
    split_ifs with hall
    · have : h i ≠ g i := by
        intro he; apply hg; funext k; by_cases hk : k = i
        · subst hk; exact he.symm
        · exact (hall k hk).symm
      simp [Ej, Matrix.diagonal_apply_ne _ this]
    · simp
  · simp

def Bm (R D : ℕ) (s : ℝ) : Matrix (Hs R D) (Hs R D) ℂ := ptens (fun _ => gM D s)
def Bi (R D : ℕ) (s : ℝ) : Matrix (Hs R D) (Hs R D) ℂ := ptens (fun _ => giM D s)

theorem Bm_Bi (hD : 0 < D) (s : ℝ) (hs : 0 < s) : Bm R D s * Bi R D s = 1 := by
  rw [Bm, Bi, ptens_mul]; simp only [gM_giM hD s hs]; exact ptens_one

theorem Bi_Bm (hD : 0 < D) (s : ℝ) (hs : 0 < s) : Bi R D s * Bm R D s = 1 := by
  rw [Bm, Bi, ptens_mul]; simp only [giM_gM hD s hs]; exact ptens_one

theorem conj_Eij (hD : 0 < D) (s : ℝ) (hs : 0 < s) (i : Fin R) (j : Fin D) :
    Bm R D s * Eij i j * Bi R D s - Eij i j =
      ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i
        (gM D s * Ej D j * giM D s - Ej D j)) := by
  rw [Bm, Bi, Eij, ptens_mul, ptens_mul, ← ptens_update_sub]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk, gM_giM hD s hs]

theorem query_step (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (Ψ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    ‖hAct (Bm R D s) (oAct Ψ)‖ ≤ (1 + 4 * (s - 1) / Real.sqrt D) * ‖hAct (Bm R D s) Ψ‖ := by
  have hs0 : 0 < s := by linarith
  set Φ := hAct (Bm R D s) Ψ with hΦ
  have hΨ : Ψ = hAct (Bi R D s) Φ := by rw [hΦ, ← hAct_mul, Bi_Bm hD s hs0, hAct_one]
  set δ := 2 * (s - 1) / Real.sqrt D
  have hδ : 0 ≤ δ := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  -- the difference term
  set Dif : EuclideanSpace ℂ (Hs R D × Qr R D W) := WithLp.toLp 2 fun p =>
    ((Bm R D s * Eij p.2.1.1.1 p.2.1.1.2 * Bi R D s - Eij p.2.1.1.1 p.2.1.1.2) *ᵥ
      (fun h => Φ (h, flipQ p.2) - Φ (h, p.2))) p.1
  have hsplit : hAct (Bm R D s) (oAct Ψ) = oAct Φ + Dif := by
    ext ⟨h, q⟩
    obtain ⟨⟨⟨i, j⟩, b⟩, w⟩ := q
    -- `oAct Ψ` as `Ψ + E (Ψ∘flip − Ψ)`
    have e1 : ∀ g : Hs R D, (oAct Ψ) (g, (((i, j), b), w)) =
        Ψ (g, (((i, j), b), w)) + (Eij i j *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
          Ψ (g', (((i, j), b), w))) g := by
      intro g
      rw [Eij_mulVec]; simp only [oAct, PiLp.toLp_apply]
      split_ifs <;> ring
    have e2 : (oAct Φ) (h, (((i, j), b), w)) =
        Φ (h, (((i, j), b), w)) + (Eij i j *ᵥ fun g' => Φ (g', flipQ (((i, j), b), w)) -
          Φ (g', (((i, j), b), w))) h := by
      rw [Eij_mulVec]; simp only [oAct, PiLp.toLp_apply]
      split_ifs <;> ring
    have hcol : ∀ q', (fun g' => Ψ (g', q')) = Bi R D s *ᵥ fun g' => Φ (g', q') := by
      intro q'; funext g'; rw [hΨ]; simp [hAct, Matrix.mulVec, dotProduct]
    have hcolΦ : ∀ q', (fun g' => Φ (g', q')) = Bm R D s *ᵥ fun g' => Ψ (g', q') := by
      intro q'; funext g'; rw [hΦ]; simp [hAct, Matrix.mulVec, dotProduct]
    simp only [hAct, PiLp.toLp_apply, PiLp.add_apply, e1, mul_add, Finset.sum_add_distrib]
    rw [e2]
    simp only [Dif, PiLp.toLp_apply]
    have hBΨ : ∑ g, Bm R D s h g * Ψ (g, (((i, j), b), w)) = Φ (h, (((i, j), b), w)) := by
      rw [hΦ]; simp [hAct]
    rw [hBΨ, add_assoc]
    congr 1
    have hBE : ∑ g, Bm R D s h g * (Eij i j *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
        Ψ (g', (((i, j), b), w))) g =
        ((Bm R D s * Eij i j) *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
          Ψ (g', (((i, j), b), w))) h := by
      rw [← Matrix.mulVec_mulVec]; rfl
    rw [hBE]
    have hdiffΨ : (fun g' => Ψ (g', flipQ (((i, j), b), w)) - Ψ (g', (((i, j), b), w))) =
        Bi R D s *ᵥ fun g' => Φ (g', flipQ (((i, j), b), w)) - Φ (g', (((i, j), b), w)) := by
      rw [show (fun g' => Φ (g', flipQ (((i, j), b), w)) - Φ (g', (((i, j), b), w))) =
        (fun g' => Φ (g', flipQ (((i, j), b), w))) - (fun g' => Φ (g', (((i, j), b), w))) from rfl,
        Matrix.mulVec_sub, ← hcol, ← hcol]; rfl
    rw [hdiffΨ, Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, Matrix.sub_mulVec]
    ring
  -- bound the difference
  have hDif : ‖Dif‖ ≤ 2 * δ * ‖Φ‖ := by
    have hcolD : ∀ q, ‖col Dif q‖ ≤ δ * (‖col Φ (flipQ q)‖ + ‖col Φ q‖) := by
      intro q
      have hc : col Dif q = mv (Bm R D s * Eij q.1.1.1 q.1.1.2 * Bi R D s - Eij q.1.1.1 q.1.1.2)
          (col Φ (flipQ q) - col Φ q) := by
        ext h; simp [col, Dif, mv]; rfl
      rw [hc, conj_Eij hD s hs0]
      refine (row_bound _ _ δ hδ (Delta_bound hD s hs _) _).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hδ
    have hsq : ‖Dif‖ ^ 2 ≤ (2 * δ * ‖Φ‖) ^ 2 := by
      rw [norm_sq_cols, mul_pow, norm_sq_cols, Finset.mul_sum]
      have hflip : ∑ q, ‖col Φ (flipQ q)‖ ^ 2 = ∑ q, ‖col Φ q‖ ^ 2 :=
        Fintype.sum_equiv flipQe _ _ (fun _ => rfl)
      calc ∑ q, ‖col Dif q‖ ^ 2 ≤ ∑ q, δ ^ 2 * (2 * ‖col Φ (flipQ q)‖ ^ 2 + 2 * ‖col Φ q‖ ^ 2) := by
            refine Finset.sum_le_sum (fun q _ => ?_)
            have h1 := hcolD q
            have h2 : ‖col Dif q‖ ^ 2 ≤ (δ * (‖col Φ (flipQ q)‖ + ‖col Φ q‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖col Φ (flipQ q)‖ - ‖col Φ q‖), sq_nonneg δ]
        _ = ∑ q, (2 * δ) ^ 2 * ‖col Φ q‖ ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hflip]
            ring
    exact le_of_sq (by positivity) hsq (norm_nonneg _)
  rw [hsplit]
  calc ‖oAct Φ + Dif‖ ≤ ‖oAct Φ‖ + ‖Dif‖ := norm_add_le _ _
    _ ≤ ‖Φ‖ + 2 * δ * ‖Φ‖ := by rw [oAct_norm]; linarith
    _ = (1 + 4 * (s - 1) / Real.sqrt D) * ‖Φ‖ := by simp only [δ]; ring

end L12

end
end


-- ===== L12/D =====
section

/-! # Lemma 12, part D: R-fold output bound and the algorithm -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ}

theorem ptens_pow_bound (K : Matrix (Fin D) (Fin D) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hK : ∀ v : EuclideanSpace ℂ (Fin D), ‖mv K v‖ ≤ c * ‖v‖) (v : EuclideanSpace ℂ (Fin R → Fin D)) :
    ‖mv (ptens (fun _ : Fin R => K)) v‖ ≤ c ^ R * ‖v‖ := by
  classical
  have key : ∀ S : Finset (Fin R), ∀ v : EuclideanSpace ℂ (Fin R → Fin D),
      ‖mv (ptens (fun i => if i ∈ S then K else 1)) v‖ ≤ c ^ S.card * ‖v‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro v; simp [ptens_one, mv_one]
    | insert i S hi ih =>
      intro v
      have e : ptens (fun k => if k ∈ insert i S then K else 1) =
          ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *
            ptens (fun k => if k ∈ S then K else 1) := by
        rw [ptens_mul]; congr 1; funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Function.update_of_ne hk, hk]
      rw [e, mv_mul, Finset.card_insert_of_notMem hi, pow_succ]
      calc _ ≤ c * ‖mv (ptens fun k => if k ∈ S then K else 1) v‖ := row_bound i K c hc hK _
        _ ≤ c * (c ^ S.card * ‖v‖) := mul_le_mul_of_nonneg_left (ih v) hc
        _ = c ^ S.card * c * ‖v‖ := by ring
  have := key Finset.univ v
  simpa using this

/-! ### Joint states -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Apply `U` to the algorithm register. -/
def qAct (U : Matrix (Qr R D W) (Qr R D W) ℂ) (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => ∑ q, U p.2 q * Φ (p.1, q)

theorem hAct_qAct (X : Matrix (Hs R D) (Hs R D) ℂ) (U : Matrix (Qr R D W) (Qr R D W) ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : hAct X (qAct U Φ) = qAct U (hAct X Φ) := by
  ext ⟨h, q⟩
  simp only [hAct, qAct, PiLp.toLp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)); ring

theorem unit_dot (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (v : Qr R D W → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU; simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, Matrix.one_mulVec]

theorem sum_normsq_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem qAct_norm (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : ‖qAct U Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have := unit_dot U hU (fun q => Φ (h, q))
  rw [← sum_normsq_eq_dot, ← sum_normsq_eq_dot] at this
  have := congrArg Complex.re this
  simp only [Complex.ofReal_re] at this
  simpa [qAct, Matrix.mulVec, dotProduct] using this

end L12

end
end


-- ===== L12/E =====
section

/-! # Lemma 12, part E: the algorithm, the encoding, and the theorem -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}

/-! ### Encoding -/

theorem yIn_mem (h : Hs R D) : yIn h ∈ frdDomain R D := by
  simp only [frdDomain, lrDomain, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have : (Finset.univ.filter fun j : Fin D => yIn h (i, j) = true) = {h i} := by
    ext j; simp [yIn, eq_comm]
  rw [this, Finset.card_singleton]

theorem lr_eq (h : Hs R D) (i : Fin R) :
    lrValue (fun j => yIn h (i, j)) = decide (D / 2 ≤ (h i).val) := by
  simp only [lrValue, yIn, decide_eq_true_eq]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, hj, hle⟩; rw [hj]; exact hle
  · intro hle; exact ⟨h i, rfl, hle⟩

theorem sign_foldl {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    (if l.foldl (fun acc i => xor acc (p i)) b then (-1 : ℂ) else 1) =
      (if b then (-1 : ℂ) else 1) * (l.map fun i => if p i then (-1 : ℂ) else 1).prod := by
  induction l generalizing b with
  | nil => cases b <;> simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.prod_cons]
    cases b <;> cases p x <;> simp

def chi (h : Hs R D) : ℂ := ∏ i, if D / 2 ≤ (h i).val then (-1 : ℂ) else 1

theorem frd_sign (h : Hs R D) : (if frdValue (yIn h) then (-1 : ℂ) else 1) = chi h := by
  rw [frdValue, sign_foldl, chi, Fin.prod_univ_def]
  simp only [Bool.false_eq_true, ite_false, one_mul, lr_eq, decide_eq_true_eq]

/-! ### Joint state of the algorithm -/

def Psi (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin (T + 1)) :
    EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => (A.stateAt (xorOracle (yIn p.1)) t) p.2

theorem xor_kron (y : Fin R × Fin D → Bool) (ψ : EuclideanSpace ℂ (Qr R D W)) (q : Qr R D W) :
    (act (Matrix.kronecker (xorOracle y) (1 : Matrix W W ℂ)) ψ) q = ψ ((q.1.1, q.1.2 + y q.1.1), q.2) := by
  obtain ⟨⟨a, b⟩, w⟩ := q
  simp only [act, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((a, b + y a), w)]
  · have hb : ∀ b c : Bool, b = b + c + c := by decide
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, xorOracle, ← hb]
  · intro p _ hp
    obtain ⟨⟨a', b'⟩, w'⟩ := p
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, xorOracle, Matrix.of_apply, Matrix.one_apply]
    have hb : ∀ b c : Bool, b + c + c = b := by decide
    by_cases h1 : a = a' ∧ b = b' + y a'
    · by_cases h2 : w = w'
      · exfalso; apply hp; obtain ⟨rfl, rfl⟩ := h1; subst h2; simp [hb]
      · simp [h2]
    · simp [h1]
  · simp

theorem Psi_zero (A : QueryAlg (Fin R × Fin D) Bool W T) :
    Psi A 0 = WithLp.toLp 2 fun p => (act (A.U 0 : Matrix _ _ ℂ) A.start) p.2 := by
  ext p; simp [Psi, QueryAlg.stateAt]

theorem stateAt_succ (A : QueryAlg (Fin R × Fin D) Bool W T)
    (O : Matrix ((Fin R × Fin D) × Bool) ((Fin R × Fin D) × Bool) ℂ) (t : Fin T) :
    A.stateAt O t.succ = act (A.U t.succ : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix W W ℂ)) (A.stateAt O t.castSucc)) := by
  unfold QueryAlg.stateAt; rw [Fin.induction_succ]

theorem Psi_succ (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin T) :
    Psi A t.succ = qAct (A.U t.succ : Matrix _ _ ℂ) (oAct (Psi A t.castSucc)) := by
  ext ⟨h, q⟩
  have e := stateAt_succ A (xorOracle (yIn h)) t
  have hx := xor_kron (yIn h) (A.stateAt (xorOracle (yIn h)) t.castSucc)
  simp only [Psi, PiLp.toLp_apply, e, qAct]
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun q' _ => ?_)
  congr 1
  have hq := hx q'
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] at hq
  rw [hq]
  obtain ⟨⟨⟨i, j⟩, b⟩, w⟩ := q'
  simp only [oAct, WithLp.ofLp_toLp, yIn, flipQ]
  have hbt : ∀ b : Bool, b + true = !b := by decide
  have hbf : ∀ b : Bool, b + false = b := by decide
  by_cases hij : h i = j <;> simp [hij, hbt, hbf]

theorem unit_norm (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (v : EuclideanSpace ℂ (Qr R D W)) : ‖act U v‖ = ‖v‖ := by
  have h := unit_dot U hU (WithLp.ofLp v)
  rw [← sum_normsq_eq_dot, ← sum_normsq_eq_dot] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re] at h2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1

theorem Psi_norm (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin (T + 1)) :
    ‖Psi A t‖ ^ 2 = (D : ℝ) ^ R := by
  induction t using Fin.induction with
  | zero =>
    have h1 := unit_norm _ (A.U 0).2 A.start
    rw [A.start_unit] at h1
    have h2 : ∑ x, ‖(act (A.U 0 : Matrix _ _ ℂ) A.start) x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, h1]; simp
    rw [Psi_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [WithLp.ofLp_toLp, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  | succ t ih =>
    rw [Psi_succ, qAct_norm _ (A.U t.succ).2, oAct_norm, ih]

theorem progress (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (A : QueryAlg (Fin R × Fin D) Bool W T)
    (t : Fin (T + 1)) :
    ‖hAct (Bm R D s) (Psi A t)‖ ≤ (1 + 4 * (s - 1) / Real.sqrt D) ^ (t : ℕ) * Real.sqrt ((D : ℝ) ^ R) := by
  have hx : 0 ≤ 4 * (s - 1) / Real.sqrt D := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  induction t using Fin.induction with
  | zero =>
    have e : hAct (Bm R D s) (Psi A 0) = Psi A 0 := by
      rw [Psi_zero]; ext ⟨h, q⟩
      simp only [hAct, PiLp.toLp_apply, ← Finset.sum_mul]
      rw [Bm, ptens_rowsum]; simp [gM_rowsum hD]
    rw [e, ← Real.sqrt_sq (norm_nonneg _), Psi_norm]; simp
  | succ t ih =>
    rw [Psi_succ, hAct_qAct, qAct_norm _ (A.U t.succ).2]
    refine (query_step hD s hs _).trans ?_
    rw [Fin.val_succ, pow_succ]
    calc _ ≤ (1 + 4 * (s - 1) / Real.sqrt D) *
          ((1 + 4 * (s - 1) / Real.sqrt D) ^ (t.castSucc : ℕ) * Real.sqrt ((D : ℝ) ^ R)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by simp only [Fin.val_castSucc]; ring

end L12

end
end


-- ===== L12/F =====
section

/-! # Lemma 12, part F: bias bounds and the theorem -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}

def chiR (h : Hs R D) : ℝ := ∏ i, if D / 2 ≤ (h i).val then (-1 : ℝ) else 1

theorem frd_signR (h : Hs R D) : (if frdValue (yIn h) then (-1 : ℝ) else 1) = chiR h := by
  have := frd_sign h
  apply Complex.ofReal_injective
  rw [chiR, Complex.ofReal_prod]
  convert this using 1
  · split_ifs <;> simp
  · rw [chi]; refine Finset.prod_congr rfl (fun i _ => ?_); split_ifs <;> simp

theorem ptens_diag (d : Fin D → ℂ) :
    ptens (fun _ : Fin R => Matrix.diagonal d) = Matrix.diagonal (fun h => ∏ i, d (h i)) := by
  ext h g
  simp only [ptens, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hg : h = g
  · subst hg; simp
  · rw [if_neg hg]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem cs_dot {ι : Type*} [Fintype ι] (u w : EuclideanSpace ℂ ι) :
    ‖star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp w‖ ≤ ‖u‖ * ‖w‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u w
  have e : inner ℂ u w = star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rwa [e] at h

/-- Column bound for the parity bias. -/
theorem col_bias (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s)
    (u : EuclideanSpace ℂ (Hs R D)) :
    |∑ h, chiR h * ‖(mv (Bi R D s) u) h‖ ^ 2| ≤ (2 / s) ^ R * ‖u‖ ^ 2 := by
  set K := ptens (fun _ : Fin R => giM D s * zM D * giM D s)
  have hK : K = (Bi R D s)ᴴ * ptens (fun _ : Fin R => zM D) * Bi R D s := by
    rw [Bi, ptens_herm, ptens_mul, ptens_mul]; simp only [giM_herm]; rfl
  have hZ : ptens (fun _ : Fin R => zM D) = Matrix.diagonal (fun h => ((chiR h : ℝ) : ℂ)) := by
    rw [zM, ptens_diag]; congr 1; funext h; rw [chiR, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_); split_ifs <;> simp
  set v := mv (Bi R D s) u
  have e : ((∑ h, chiR h * ‖v h‖ ^ 2 : ℝ) : ℂ) = star (WithLp.ofLp u) ⬝ᵥ (K *ᵥ WithLp.ofLp u) := by
    rw [hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hZ]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
    push_cast
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have : ((‖v h‖ ^ 2 : ℝ) : ℂ) = star (v h) * v h := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at this
    rw [this]; simp only [v, mv, WithLp.ofLp_toLp]; ring
  have hKb : ‖mv K u‖ ≤ (2 / s) ^ R * ‖u‖ :=
    ptens_pow_bound _ (2 / s) (by positivity) (Kout_bound hD heven s hs) u
  calc |∑ h, chiR h * ‖v h‖ ^ 2| = ‖((∑ h, chiR h * ‖v h‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp (mv K u)‖ := by rw [e]; rfl
    _ ≤ ‖u‖ * ‖mv K u‖ := cs_dot _ _
    _ ≤ ‖u‖ * ((2 / s) ^ R * ‖u‖) := mul_le_mul_of_nonneg_left hKb (norm_nonneg _)
    _ = (2 / s) ^ R * ‖u‖ ^ 2 := by ring

theorem bias_upper (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s)
    (Ψ : EuclideanSpace ℂ (Hs R D × Qr R D W)) (m : Qr R D W → ℝ) (hm : ∀ q, m q = 1 ∨ m q = -1) :
    ∑ h, ∑ q, chiR h * m q * ‖Ψ (h, q)‖ ^ 2 ≤ (2 / s) ^ R * ‖hAct (Bm R D s) Ψ‖ ^ 2 := by
  have hs0 : 0 < s := by linarith
  set Φ := hAct (Bm R D s) Ψ
  have hΨ : Ψ = hAct (Bi R D s) Φ := by rw [← hAct_mul, Bi_Bm hD s hs0, hAct_one]
  have hcol : ∀ q, (fun h => Ψ (h, q)) = fun h => (mv (Bi R D s) (col Φ q)) h := by
    intro q; funext h; rw [hΨ]; simp [hAct, mv, col, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, norm_sq_cols, Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  have hq := congrFun (hcol q)
  have e : ∑ h, chiR h * m q * ‖Ψ (h, q)‖ ^ 2 =
      m q * ∑ h, chiR h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun h _ => ?_); rw [hq h]; ring
  rw [e]
  have hb := col_bias hD heven s hs (col Φ q)
  rcases hm q with h1 | h1 <;> rw [h1]
  · linarith [le_abs_self (∑ h, chiR (R := R) (D := D) h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2)]
  · linarith [neg_abs_le (∑ h, chiR (R := R) (D := D) h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2)]

def mq (out : Qr R D W → Bool) (q : Qr R D W) : ℝ := if out q then -1 else 1

theorem bias_lower (A : QueryAlg (Fin R × Fin D) Bool W T) (out : Qr R D W → Bool) (c : ℝ)
    (hcomp : A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R)) :
    2 * c ^ R * (D : ℝ) ^ R ≤ ∑ h, ∑ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
  have hN := Psi_norm A (Fin.last T)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hN
  have per : ∀ h : Hs R D, 1 + 2 * c ^ R - ∑ q, ‖Psi A (Fin.last T) (h, q)‖ ^ 2 ≤
      ∑ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
    intro h
    have hc := hcomp (yIn h) (yIn_mem h)
    simp only [QueryAlg.outputProb, probEvent, prob, QueryAlg.finalState, ket,
      EuclideanSpace.inner_single_left, map_one, one_mul] at hc
    set F := frdValue (yIn h)
    have hchi : chiR h = if F then -1 else 1 := (frd_signR h).symm
    have hterm : ∀ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 =
        (if out q = F then 2 * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 else 0) -
          ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
      intro q; rw [hchi, mq]; cases F <;> cases out q <;> simp <;> ring
    simp only [hterm, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have : ∑ q ∈ Finset.univ.filter (fun q => out q = F), ‖Psi A (Fin.last T) (h, q)‖ ^ 2 =
        ∑ z ∈ Finset.univ.filter (fun z => out z = F),
          ‖(A.stateAt (xorOracle (yIn h)) (Fin.last T)) z‖ ^ 2 := rfl
    rw [this]
    linarith
  calc 2 * c ^ R * (D : ℝ) ^ R = ∑ h : Hs R D, (1 + 2 * c ^ R) - (D : ℝ) ^ R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
    _ = ∑ h : Hs R D, (1 + 2 * c ^ R - ∑ q, ‖Psi A (Fin.last T) (h, q)‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, hN]
    _ ≤ _ := Finset.sum_le_sum (fun h _ => per h)

theorem main_bound (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) (R D : ℕ) (hR : 0 < R) (hD2 : 2 ≤ D)
    (heven : Even D) (W : Type) [Fintype W] [DecidableEq W] (T : ℕ)
    (A : QueryAlg (Fin R × Fin D) Bool W T) (out : ((Fin R × Fin D) × Bool) × W → Bool)
    (hcomp : A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R)) :
    c * Real.log 2 / 32 * R * Real.sqrt D ≤ T := by
  have hD : 0 < D := by omega
  set s : ℝ := 4 / c with hs_def
  have hs8 : 8 ≤ s := by rw [hs_def, le_div_iff₀ hc0]; linarith
  have hs1 : 1 ≤ s := by linarith
  set x : ℝ := 4 * (s - 1) / Real.sqrt D
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hx0 : 0 ≤ x := by have : 0 ≤ s - 1 := by linarith
                         positivity
  set N : ℝ := (D : ℝ) ^ R
  have hN : 0 < N := by positivity
  have hlo := bias_lower A out c hcomp
  have hup := bias_upper hD heven s hs1 (Psi A (Fin.last T)) (mq out)
    (fun q => by unfold mq; split_ifs <;> simp)
  have hprog := progress hD s hs1 A (Fin.last T)
  simp only [Fin.val_last] at hprog
  have hsq : ‖hAct (Bm R D s) (Psi A (Fin.last T))‖ ^ 2 ≤ (1 + x) ^ (2 * T) * N := by
    have := pow_le_pow_left₀ (norm_nonneg _) hprog 2
    rw [mul_pow, Real.sq_sqrt hN.le, ← pow_mul, mul_comm T 2] at this
    exact this
  have h2s : 2 / s = c / 2 := by rw [hs_def]; field_simp; ring
  -- 2 c^R N ≤ (c/2)^R (1+x)^{2T} N
  have key : 2 * c ^ R * N ≤ (c / 2) ^ R * ((1 + x) ^ (2 * T) * N) := by
    have := hlo.trans hup
    rw [h2s] at this
    exact this.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have key2 : 2 * 2 ^ R ≤ (1 + x) ^ (2 * T) := by
    have k1 : 2 * c ^ R ≤ (c / 2) ^ R * (1 + x) ^ (2 * T) := by
      rw [← mul_assoc] at key; exact le_of_mul_le_mul_right key hN
    have e : 2 * c ^ R = (c / 2) ^ R * (2 * 2 ^ R) := by rw [div_pow]; field_simp
    rw [e] at k1
    exact le_of_mul_le_mul_left k1 (by positivity)
  -- take logs
  have hlog : ((R : ℝ) + 1) * Real.log 2 ≤ 2 * T * x := by
    have h1 : Real.log (2 * 2 ^ R) ≤ Real.log ((1 + x) ^ (2 * T)) :=
      Real.log_le_log (by positivity) key2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (1 + x) ≤ x := by
      have := Real.add_one_le_exp x
      calc Real.log (1 + x) ≤ Real.log (Real.exp x) := Real.log_le_log (by linarith) (by linarith)
        _ = x := Real.log_exp x
    push_cast at h1
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + x by linarith)]
  have hxle : x ≤ 16 / (c * Real.sqrt D) := by
    simp only [x]
    rw [div_le_div_iff₀ hsD (by positivity), hs_def]
    have : 4 * (4 / c - 1) * (c * Real.sqrt D) = (16 - 4 * c) * Real.sqrt D := by field_simp; ring
    rw [this]; nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : ((R : ℝ) + 1) * Real.log 2 ≤ 2 * T * (16 / (c * Real.sqrt D)) :=
    hlog.trans (mul_le_mul_of_nonneg_left hxle (by positivity))
  have : c * Real.log 2 / 32 * R * Real.sqrt D ≤ c * Real.log 2 / 32 * ((R : ℝ) + 1) * Real.sqrt D := by
    gcongr; linarith
  refine this.trans ?_
  have e : 2 * (T : ℝ) * (16 / (c * Real.sqrt D)) = 32 * T / (c * Real.sqrt D) := by ring
  rw [e, le_div_iff₀ (by positivity)] at hT
  have : c * Real.log 2 / 32 * ((R : ℝ) + 1) * Real.sqrt D =
      ((R : ℝ) + 1) * Real.log 2 * (c * Real.sqrt D) / 32 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  linarith

end L12

end
end


-- ===== T10/Law =====
section

/-! # Theorem 10, part Law: Kraus-refined pure-state semantics of query programs -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle
open scoped ComplexConjugate

noncomputable section

namespace T10

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]

/-- Weight of one step. -/
def stepW (weight : Fin r → ℕ) : FiniteOracleStep J ctl I → ℕ
  | .known _ => 0
  | .query k _ _ _ => weight k
  | .controlledQuery k _ _ _ _ => weight k

/-- Pure (unnormalised) density of a vector. -/
def pd (v : I → ℂ) : Matrix I I ℂ := Matrix.of fun a b => v a * conj (v b)

/-- Kraus-refined pure-state law. -/
def vlaw (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ) :
    QueryProgram J ctl I → (I → ℂ) → List ((Bool × (I → ℂ)) × ℕ)
  | .halt b, v => [((b, v), 0)]
  | .apply step next, v =>
      (vlaw O weight next (step.mat O *ᵥ v)).map fun l => (l.1, l.2 + stepW weight step)
  | .instrument _ M next, v => (List.finRange _).flatMap fun o =>
      (List.finRange (M.multiplicity o)).flatMap fun j => vlaw O weight (next o) (M.kraus o j *ᵥ v)

theorem pd_conj (K : Matrix I I ℂ) (v : I → ℂ) : K * pd v * Kᴴ = pd (K *ᵥ v) := by
  ext a b
  simp only [pd, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  simp [RCLike.star_def]; ring

variable {M : Type*} [AddCommMonoid M]

theorem lsum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem law_zero (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (F : Bool → ℕ → (Matrix I I ℂ →+ M)) :
    ((queryProgramLaw O weight P 0).map fun l => F l.1.1 l.2 l.1.2).sum = 0 := by
  induction P generalizing F with
  | halt b => simp [queryProgramLaw]
  | apply step next ih =>
      simp only [queryProgramLaw, List.map_map]
      have : conjSuperop (step.mat O) (0 : Matrix I I ℂ) = 0 := by simp [conjSuperop]
      rw [this]
      exact ih (fun b n => F b (n + _))
  | instrument m Mi next ih =>
      simp only [queryProgramLaw, lsum_flatMap]
      have : ∀ o, CopyMeasurements.instrumentBranch Mi o (0 : Matrix I I ℂ) = 0 := by
        intro o; simp [CopyMeasurements.instrumentBranch, krausApply]
      simp only [this]
      have : ∀ o, ((queryProgramLaw O weight (next o) 0).map fun l => F l.1.1 l.2 l.1.2).sum = 0 :=
        fun o => ih o F
      simp [this]

theorem law_add (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (F : Bool → ℕ → (Matrix I I ℂ →+ M)) (ρ σ : Matrix I I ℂ) :
    ((queryProgramLaw O weight P (ρ + σ)).map fun l => F l.1.1 l.2 l.1.2).sum =
      ((queryProgramLaw O weight P ρ).map fun l => F l.1.1 l.2 l.1.2).sum +
      ((queryProgramLaw O weight P σ).map fun l => F l.1.1 l.2 l.1.2).sum := by
  induction P generalizing F ρ σ with
  | halt b => simp [queryProgramLaw]
  | apply step next ih =>
      simp only [queryProgramLaw, List.map_map]
      have : conjSuperop (step.mat O) (ρ + σ) =
          conjSuperop (step.mat O) ρ + conjSuperop (step.mat O) σ := by
        simp [conjSuperop, Matrix.mul_add, Matrix.add_mul]
      rw [this]
      exact ih (fun b n => F b (n + _)) _ _
  | instrument m Mi next ih =>
      simp only [queryProgramLaw, lsum_flatMap]
      have : ∀ o, CopyMeasurements.instrumentBranch Mi o (ρ + σ) =
          CopyMeasurements.instrumentBranch Mi o ρ + CopyMeasurements.instrumentBranch Mi o σ := by
        intro o; simp [CopyMeasurements.instrumentBranch, krausApply, Matrix.mul_add,
          Matrix.add_mul, Finset.sum_add_distrib]
      simp only [this, ih]
      exact List.sum_map_add

theorem law_sum (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (F : Bool → ℕ → (Matrix I I ℂ →+ M)) {ι : Type*}
    (s : Finset ι) (ρ : ι → Matrix I I ℂ) :
    ((queryProgramLaw O weight P (∑ i ∈ s, ρ i)).map fun l => F l.1.1 l.2 l.1.2).sum =
      ∑ i ∈ s, ((queryProgramLaw O weight P (ρ i)).map fun l => F l.1.1 l.2 l.1.2).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using law_zero O weight P F
  | insert a s ha ih => rw [Finset.sum_insert ha, law_add, ih, Finset.sum_insert ha]

/-- The pure-state law reproduces every additive statistic of `queryProgramLaw`. -/
theorem law_eq (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (F : Bool → ℕ → (Matrix I I ℂ →+ M)) (v : I → ℂ) :
    ((queryProgramLaw O weight P (pd v)).map fun l => F l.1.1 l.2 l.1.2).sum =
      ((vlaw O weight P v).map fun l => F l.1.1 l.2 (pd l.1.2)).sum := by
  induction P generalizing F v with
  | halt b => simp [queryProgramLaw, vlaw]
  | apply step next ih =>
      simp only [queryProgramLaw, vlaw, List.map_map]
      have e : conjSuperop (step.mat O) (pd v) = pd (step.mat O *ᵥ v) := pd_conj _ _
      rw [e]
      have h1 := ih (fun b n => F b (n + stepW weight step)) (step.mat O *ᵥ v)
      simp only [Function.comp_def]
      cases step <;> exact h1
  | instrument m Mi next ih =>
      simp only [queryProgramLaw, vlaw, lsum_flatMap]
      congr 1
      refine List.map_congr_left (fun o _ => ?_)
      have e : CopyMeasurements.instrumentBranch Mi o (pd v) =
          ∑ j, pd (Mi.kraus o j *ᵥ v) := by
        simp only [CopyMeasurements.instrumentBranch, krausApply, pd_conj]
      rw [e, law_sum, ← Fin.sum_univ_def]
      exact Finset.sum_congr rfl (fun j _ => ih o F _)

/-- Flags and vectors of the pure-state law do not depend on the weight. -/
theorem vlaw_fst (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (w1 w2 : Fin r → ℕ)
    (P : QueryProgram J ctl I) (v : I → ℂ) :
    (vlaw O w1 P v).map Prod.fst = (vlaw O w2 P v).map Prod.fst := by
  induction P generalizing v with
  | halt b => rfl
  | apply step next ih => simp only [vlaw, List.map_map]; simpa [Function.comp_def] using ih _
  | instrument m Mi next ih =>
      simp only [vlaw, List.map_flatMap]
      congr 1; funext o; congr 1; funext j; exact ih o _

end T10

end
end


-- ===== T10/Joint =====
section

/-! # Theorem 10, part Joint: joint (input-superposed) law and the discounted invariant -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle
open scoped ComplexConjugate

noncomputable section

namespace T10

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]
  {α : Type} [Fintype α] [DecidableEq α]

/-- Apply an input-dependent matrix to the joint state. -/
def jAct (M : α → Matrix I I ℂ) (Φ : EuclideanSpace ℂ (α × I)) : EuclideanSpace ℂ (α × I) :=
  WithLp.toLp 2 fun p => ∑ x, M p.1 p.2 x * Φ (p.1, x)

/-- Act on the input register. -/
def hA (X : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × I)) : EuclideanSpace ℂ (α × I) :=
  WithLp.toLp 2 fun p => ∑ g, X p.1 g * Φ (g, p.2)

/-- Slice at input `h`. -/
def sl (Φ : EuclideanSpace ℂ (α × I)) (h : α) : I → ℂ := fun x => Φ (h, x)

/-- Joint law. -/
def jlaw (O : α → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ) :
    QueryProgram J ctl I → EuclideanSpace ℂ (α × I) → List ((Bool × EuclideanSpace ℂ (α × I)) × ℕ)
  | .halt b, Φ => [((b, Φ), 0)]
  | .apply step next, Φ =>
      (jlaw O weight next (jAct (fun h => step.mat (O h)) Φ)).map fun l => (l.1, l.2 + stepW weight step)
  | .instrument _ M next, Φ => (List.finRange _).flatMap fun o =>
      (List.finRange (M.multiplicity o)).flatMap fun j =>
        jlaw O weight (next o) (jAct (fun _ => M.kraus o j) Φ)

theorem jlaw_proj (O : α → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (Φ : EuclideanSpace ℂ (α × I)) (h : α) :
    (jlaw O weight P Φ).map (fun l => ((l.1.1, sl l.1.2 h), l.2)) = vlaw (O h) weight P (sl Φ h) := by
  induction P generalizing Φ with
  | halt b => rfl
  | apply step next ih =>
      simp only [jlaw, vlaw]
      have := ih (jAct (fun h => step.mat (O h)) Φ)
      change _ = List.map _ (vlaw (O h) weight next (sl (jAct (fun h => step.mat (O h)) Φ) h))
      rw [← this, List.map_map, List.map_map]; rfl
  | instrument m Mi next ih =>
      simp only [jlaw, vlaw, List.map_flatMap]
      congr 1; funext o; congr 1; funext j
      exact ih o _

omit [DecidableEq I] in
theorem hA_jAct_const (X : Matrix α α ℂ) (K : Matrix I I ℂ) (Φ : EuclideanSpace ℂ (α × I)) :
    hA X (jAct (fun _ => K) Φ) = jAct (fun _ => K) (hA X Φ) := by
  ext ⟨h, x⟩
  simp only [hA, jAct, PiLp.toLp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)); ring

omit [DecidableEq α] [DecidableEq I] in
theorem norm_sq_slices (Φ : EuclideanSpace ℂ (α × I)) :
    ‖Φ‖ ^ 2 = ∑ h, ∑ x, ‖Φ (h, x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

omit [DecidableEq α] in
/-- Kraus completeness for the joint state. -/
theorem kraus_complete {O' : Type} [Fintype O'] (mult : O' → ℕ)
    (K : (o : O') → Fin (mult o) → Matrix I I ℂ) (hK : ∑ o, ∑ j, (K o j)ᴴ * K o j = 1)
    (Φ : EuclideanSpace ℂ (α × I)) :
    ∑ o, ∑ j, ‖jAct (fun _ => K o j) Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  have key : ∀ v : I → ℂ, ∑ o, ∑ j, ∑ x, ‖(K o j *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
    intro v
    have hc : ∀ w : I → ℂ, ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
      intro w
      simp only [dotProduct, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    apply Complex.ofReal_injective
    push_cast
    have : ∀ o j, ((∑ x, ‖(K o j *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (((K o j)ᴴ * K o j) *ᵥ v) := by
      intro o j
      rw [hc, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have e2 : ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := hc v
    push_cast at this e2
    simp only [this, e2]
    rw [show star v ⬝ᵥ v = star v ⬝ᵥ ((∑ o, ∑ j, (K o j)ᴴ * K o j) *ᵥ v) by
      rw [hK, Matrix.one_mulVec]]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
  simp only [norm_sq_slices]
  rw [show (∑ o, ∑ j, ∑ h, ∑ x, ‖(jAct (fun _ => K o j) Φ) (h, x)‖ ^ 2) =
      ∑ h, ∑ o, ∑ j, ∑ x, ‖(K o j *ᵥ sl Φ h) x‖ ^ 2 by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.sum_comm]
    rfl]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  exact key (sl Φ h)

omit [DecidableEq I] in
theorem lsum_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [Fin.sum_univ_def]

/-- The discounted invariant. -/
theorem jlaw_pot (O : α → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (B : Matrix α α ℂ) (lam : ℝ) (hlam : 1 ≤ lam)
    (hstep : ∀ (step : FiniteOracleStep J ctl I) (Φ : EuclideanSpace ℂ (α × I)),
      ‖hA B (jAct (fun h => step.mat (O h)) Φ)‖ ≤ lam ^ stepW weight step * ‖hA B Φ‖)
    (P : QueryProgram J ctl I) (Φ : EuclideanSpace ℂ (α × I)) :
    ((jlaw O weight P Φ).map fun l => ((lam ^ l.2)⁻¹) ^ 2 * ‖hA B l.1.2‖ ^ 2).sum ≤ ‖hA B Φ‖ ^ 2 := by
  have hl0 : 0 < lam := by linarith
  induction P generalizing Φ with
  | halt b => simp [jlaw]
  | apply step next ih =>
      simp only [jlaw, List.map_map, Function.comp_def]
      set Φ' := jAct (fun h => step.mat (O h)) Φ
      have e : ∀ l : (Bool × EuclideanSpace ℂ (α × I)) × ℕ,
          ((lam ^ (l.2 + stepW weight step))⁻¹) ^ 2 * ‖hA B l.1.2‖ ^ 2 =
            ((lam ^ stepW weight step)⁻¹) ^ 2 * (((lam ^ l.2)⁻¹) ^ 2 * ‖hA B l.1.2‖ ^ 2) := by
        intro l; rw [pow_add, mul_inv]; ring
      simp only [e]
      rw [List.sum_map_mul_left]
      have h1 := ih Φ'
      have h2 := hstep step Φ
      have hp : 0 < lam ^ stepW weight step := pow_pos hl0 _
      calc ((lam ^ stepW weight step)⁻¹) ^ 2 *
            ((jlaw O weight next Φ').map fun l => ((lam ^ l.2)⁻¹) ^ 2 * ‖hA B l.1.2‖ ^ 2).sum
          ≤ ((lam ^ stepW weight step)⁻¹) ^ 2 * ‖hA B Φ'‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ ((lam ^ stepW weight step)⁻¹) ^ 2 * (lam ^ stepW weight step * ‖hA B Φ‖) ^ 2 := by
            gcongr
        _ = ‖hA B Φ‖ ^ 2 := by field_simp
  | instrument m Mi next ih =>
      simp only [jlaw, lsum_flatMap, lsum_finRange]
      calc ∑ o, ∑ j, ((jlaw O weight (next o) (jAct (fun _ => Mi.kraus o j) Φ)).map
            fun l => ((lam ^ l.2)⁻¹) ^ 2 * ‖hA B l.1.2‖ ^ 2).sum
          ≤ ∑ o, ∑ j, ‖hA B (jAct (fun _ => Mi.kraus o j) Φ)‖ ^ 2 :=
            Finset.sum_le_sum (fun o _ => Finset.sum_le_sum (fun j _ => ih o _))
        _ = ‖hA B Φ‖ ^ 2 := by
            simp only [hA_jAct_const]
            exact kraus_complete Mi.multiplicity Mi.kraus Mi.complete _

end T10

end
end


-- ===== T10/Step =====
section

/-! # Theorem 10, part Step: one-bit block oracles and the per-query bound -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle L12

noncomputable section

namespace T10

variable {R D : ℕ}

theorem hA_eq {α Q : Type} [Fintype α] [DecidableEq α] [Fintype Q] (X : Matrix α α ℂ)
    (Φ : EuclideanSpace ℂ (α × Q)) : hA X Φ = hAct X Φ := rfl

section slice

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem jAct_unitary_norm (U : Hs R D → Matrix Y Y ℂ) (hU : ∀ h, U h ∈ Matrix.unitaryGroup Y ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × Y)) : ‖jAct U Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have hd : star (U h *ᵥ fun q => Φ (h, q)) ⬝ᵥ (U h *ᵥ fun q => Φ (h, q)) =
      star (fun q => Φ (h, q)) ⬝ᵥ (fun q => Φ (h, q)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have : (U h)ᴴ * U h = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp (hU h); simpa [Matrix.star_eq_conjTranspose] using this
    rw [this, Matrix.one_mulVec]
  rw [← sum_normsq_eq_dot, ← sum_normsq_eq_dot] at hd
  have := congrArg Complex.re hd
  simp only [Complex.ofReal_re] at this
  simpa [jAct, Matrix.mulVec, dotProduct] using this

/-- The bit read by an address with key `c`. -/
def bitc (c : Option (Fin R × Fin D)) (h : Hs R D) : Bool :=
  match c with
  | none => false
  | some p => decide (h p.1 = p.2)

theorem jAct_sub (U V : Matrix Y Y ℂ) (Φ : EuclideanSpace ℂ (Hs R D × Y)) :
    jAct (fun _ => U - V) Φ = jAct (fun _ => U) Φ - jAct (fun _ => V) Φ := by
  ext ⟨h, y⟩; simp [jAct, sub_mul, Finset.sum_sub_distrib]

theorem jAct_split (i : Fin R) (j : Fin D) (V : Bool → Matrix Y Y ℂ) (Φ : EuclideanSpace ℂ (Hs R D × Y)) :
    jAct (fun h => V (bitc (some (i, j)) h)) Φ =
      jAct (fun _ => V false) Φ + hAct (Eij i j) (jAct (fun _ => V true - V false) Φ) := by
  ext ⟨h, y⟩
  have e : (hAct (Eij i j) (jAct (fun _ => V true - V false) Φ)) (h, y) =
      (Eij i j *ᵥ fun g => (jAct (fun _ => V true - V false) Φ) (g, y)) h := by
    simp [hAct, Matrix.mulVec, dotProduct]
  rw [PiLp.add_apply, e, Eij_mulVec]
  simp only [jAct, PiLp.toLp_apply, bitc]
  by_cases hh : h i = j
  · simp [hh, sub_mul, Finset.sum_sub_distrib]
  · simp [hh]

theorem hAct_add' {α Q : Type} [Fintype α] [DecidableEq α] [Fintype Q] (X Y' : Matrix α α ℂ)
    (Φ : EuclideanSpace ℂ (α × Q)) : hAct (X + Y') Φ = hAct X Φ + hAct Y' Φ := by
  ext ⟨h, q⟩; simp [hAct, add_mul, Finset.sum_add_distrib]

theorem slice_step (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (c : Option (Fin R × Fin D))
    (V : Bool → Matrix Y Y ℂ) (hV : ∀ b, V b ∈ Matrix.unitaryGroup Y ℂ)
    (Ψ : EuclideanSpace ℂ (Hs R D × Y)) :
    ‖hAct (Bm R D s) (jAct (fun h => V (bitc c h)) Ψ)‖ ≤
      (1 + 4 * (s - 1) / Real.sqrt D) * ‖hAct (Bm R D s) Ψ‖ := by
  have hs0 : 0 < s := by linarith
  have hδ0 : 0 ≤ 4 * (s - 1) / Real.sqrt D := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  rcases c with _ | ⟨i, j⟩
  · simp only [bitc]
    rw [← hA_eq, hA_jAct_const, jAct_unitary_norm _ (fun _ => hV false), hA_eq]
    nlinarith [norm_nonneg (hAct (Bm R D s) Ψ)]
  · set Φ := hAct (Bm R D s) Ψ with hΦ
    have hΨ : Ψ = hAct (Bi R D s) Φ := by rw [hΦ, ← hAct_mul, Bi_Bm hD s hs0, hAct_one]
    set W := jAct (fun _ => V true - V false) Φ
    have hsplit : hAct (Bm R D s) (jAct (fun h => V (bitc (some (i, j)) h)) Ψ) =
        jAct (fun h => V (bitc (some (i, j)) h)) Φ +
          hAct (Bm R D s * Eij i j * Bi R D s - Eij i j) W := by
      rw [jAct_split, jAct_split, add_assoc, hAct_matsub, ← add_sub_assoc, add_comm (hAct (Eij i j) W),
        add_sub_assoc, sub_self, add_zero]
      rw [show hAct (Bm R D s) (jAct (fun _ => V false) Ψ + hAct (Eij i j) (jAct (fun _ => V true - V false) Ψ))
          = hAct (Bm R D s) (jAct (fun _ => V false) Ψ) +
            hAct (Bm R D s) (hAct (Eij i j) (jAct (fun _ => V true - V false) Ψ)) by
        ext ⟨h, q⟩; simp [hAct, mul_add, Finset.sum_add_distrib]]
      have h1 : hAct (Bm R D s) (jAct (fun _ => V false) Ψ) = jAct (fun _ => V false) Φ := by
        rw [← hA_eq, hA_jAct_const]; rfl
      have h2 : hAct (Bm R D s) (hAct (Eij i j) (jAct (fun _ => V true - V false) Ψ)) =
          hAct (Bm R D s * Eij i j * Bi R D s) W := by
        have hc := hA_jAct_const (Bi R D s) (V true - V false) Φ
        rw [hA_eq, hA_eq] at hc
        rw [← hAct_mul, hΨ, ← hc, ← hAct_mul]
      rw [h1, h2]
    rw [hsplit]
    have hW : ‖W‖ ≤ 2 * ‖Φ‖ := by
      simp only [W, jAct_sub]
      calc ‖jAct (fun _ => V true) Φ - jAct (fun _ => V false) Φ‖
          ≤ ‖jAct (fun _ => V true) Φ‖ + ‖jAct (fun _ => V false) Φ‖ := norm_sub_le _ _
        _ = 2 * ‖Φ‖ := by
          rw [jAct_unitary_norm _ (fun _ => hV true), jAct_unitary_norm _ (fun _ => hV false)]; ring
    set δ := 2 * (s - 1) / Real.sqrt D
    have hδ : 0 ≤ δ := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    have hDel : ‖hAct (Bm R D s * Eij i j * Bi R D s - Eij i j) W‖ ≤ δ * ‖W‖ := by
      rw [conj_Eij hD s hs0]
      exact hAct_bound _ δ hδ (row_bound i _ δ hδ (Delta_bound hD s hs j)) W
    calc ‖jAct (fun h => V (bitc (some (i, j)) h)) Φ + hAct (Bm R D s * Eij i j * Bi R D s - Eij i j) W‖
        ≤ ‖jAct (fun h => V (bitc (some (i, j)) h)) Φ‖ +
            ‖hAct (Bm R D s * Eij i j * Bi R D s - Eij i j) W‖ := norm_add_le _ _
      _ ≤ ‖Φ‖ + δ * (2 * ‖Φ‖) := by
          rw [jAct_unitary_norm _ (fun _ => hV _)]
          exact add_le_add le_rfl (hDel.trans (mul_le_mul_of_nonneg_left hW hδ))
      _ = (1 + 4 * (s - 1) / Real.sqrt D) * ‖Φ‖ := by simp only [δ]; ring

end slice

end T10

end
end


-- ===== T10/Step2 =====
section

/-! # Theorem 10, part Step2: block oracles, closure, and the step hypothesis -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle L12
open scoped Kronecker

noncomputable section

namespace T10

variable {R D : ℕ}

section block

variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]

/-- Block-diagonal one-bit oracle. -/
def bmat (κ : A → Option (Fin R × Fin D)) (V : A → Bool → Matrix Y Y ℂ) (h : Hs R D) :
    Matrix (A × Y) (A × Y) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.1 (bitc (κ p.1) h) p.2 q.2 else 0

def slA (Φ : EuclideanSpace ℂ (Hs R D × (A × Y))) (a : A) : EuclideanSpace ℂ (Hs R D × Y) :=
  WithLp.toLp 2 fun p => Φ (p.1, (a, p.2))

omit [DecidableEq A] [DecidableEq Y] in
theorem norm_sq_slA (Φ : EuclideanSpace ℂ (Hs R D × (A × Y))) :
    ‖Φ‖ ^ 2 = ∑ a, ‖slA Φ a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, slA, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq A] [DecidableEq Y] in
theorem slA_hAct (X : Matrix (Hs R D) (Hs R D) ℂ) (Φ : EuclideanSpace ℂ (Hs R D × (A × Y))) (a : A) :
    slA (hAct X Φ) a = hAct X (slA Φ a) := by
  ext ⟨h, y⟩; simp [slA, hAct]

omit [DecidableEq Y] in
theorem slA_jAct (κ : A → Option (Fin R × Fin D)) (V : A → Bool → Matrix Y Y ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × (A × Y))) (a : A) :
    slA (jAct (bmat κ V) Φ) a = jAct (fun h => V a (bitc (κ a) h)) (slA Φ a) := by
  ext ⟨h, y⟩
  simp only [slA, jAct, bmat, PiLp.toLp_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp

theorem block_step (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (κ : A → Option (Fin R × Fin D))
    (V : A → Bool → Matrix Y Y ℂ) (hV : ∀ a b, V a b ∈ Matrix.unitaryGroup Y ℂ)
    (lam : ℝ) (hlam : (∀ a, κ a = none) ∨ 1 + 4 * (s - 1) / Real.sqrt D ≤ lam) (hl1 : 1 ≤ lam)
    (Ψ : EuclideanSpace ℂ (Hs R D × (A × Y))) :
    ‖hAct (Bm R D s) (jAct (bmat κ V) Ψ)‖ ≤ lam * ‖hAct (Bm R D s) Ψ‖ := by
  have hsl : ∀ a, ‖hAct (Bm R D s) (jAct (fun h => V a (bitc (κ a) h)) (slA Ψ a))‖ ≤
      lam * ‖hAct (Bm R D s) (slA Ψ a)‖ := by
    intro a
    rcases hlam with hn | hl
    · have := slice_step (R := R) hD s hs (κ a) (V a) (hV a) (slA Ψ a)
      rw [hn a] at this ⊢
      simp only [bitc] at this ⊢
      rw [← hA_eq, hA_jAct_const, jAct_unitary_norm _ (fun _ => hV a false), hA_eq]
      nlinarith [norm_nonneg (hAct (Bm R D s) (slA Ψ a))]
    · exact (slice_step hD s hs (κ a) (V a) (hV a) (slA Ψ a)).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hsq : ‖hAct (Bm R D s) (jAct (bmat κ V) Ψ)‖ ^ 2 ≤ (lam * ‖hAct (Bm R D s) Ψ‖) ^ 2 := by
    rw [norm_sq_slA, mul_pow, norm_sq_slA, Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    rw [slA_hAct, slA_jAct, slA_hAct, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hsl a) 2
  exact le_of_sq (by positivity) hsq (norm_nonneg _)

end block

/-- `M` is a (possibly free) one-bit block oracle family. -/
def OneBit (free : Prop) {X : Type} [Fintype X] [DecidableEq X] (M : Hs R D → Matrix X X ℂ) : Prop :=
  ∃ (A Y : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Y) (_ : DecidableEq Y)
    (e : X ≃ A × Y) (κ : A → Option (Fin R × Fin D)) (V : A → Bool → Matrix Y Y ℂ),
    (∀ a c, V a c ∈ Matrix.unitaryGroup Y ℂ) ∧ (free → ∀ a, κ a = none) ∧
      ∀ h, M h = (bmat κ V h).submatrix e e

section re

variable {X A Y : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype Y]
  [DecidableEq Y]

def reV (e : X ≃ A × Y) (Φ : EuclideanSpace ℂ (Hs R D × X)) : EuclideanSpace ℂ (Hs R D × (A × Y)) :=
  WithLp.toLp 2 fun p => Φ (p.1, e.symm p.2)

omit [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem reV_norm (e : X ≃ A × Y) (Φ : EuclideanSpace ℂ (Hs R D × X)) : ‖reV e Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

omit [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem reV_hAct (e : X ≃ A × Y) (B : Matrix (Hs R D) (Hs R D) ℂ) (Φ : EuclideanSpace ℂ (Hs R D × X)) :
    reV e (hAct B Φ) = hAct B (reV e Φ) := by
  ext ⟨h, p⟩; simp [reV, hAct]

omit [DecidableEq X] [DecidableEq A] [DecidableEq Y] in
theorem reV_jAct (e : X ≃ A × Y) (M : Hs R D → Matrix (A × Y) (A × Y) ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × X)) :
    reV e (jAct (fun h => (M h).submatrix e e) Φ) = jAct M (reV e Φ) := by
  ext ⟨h, p⟩
  simp only [reV, jAct, PiLp.toLp_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  exact Fintype.sum_equiv e _ _ (fun x => by simp)

end re

theorem onebit_step {X : Type} [Fintype X] [DecidableEq X] (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s)
    (free : Prop) (M : Hs R D → Matrix X X ℂ) (hM : OneBit free M) (lam : ℝ)
    (hlam : free ∨ 1 + 4 * (s - 1) / Real.sqrt D ≤ lam) (hl1 : 1 ≤ lam)
    (Ψ : EuclideanSpace ℂ (Hs R D × X)) :
    ‖hAct (Bm R D s) (jAct M Ψ)‖ ≤ lam * ‖hAct (Bm R D s) Ψ‖ := by
  obtain ⟨A, Y, _, _, _, _, e, κ, V, hV, hfree, hMe⟩ := hM
  have hfun : M = fun h => (bmat κ V h).submatrix e e := funext hMe
  rw [← reV_norm e, reV_hAct, hfun, reV_jAct, ← reV_norm e (hAct _ Ψ), reV_hAct]
  refine block_step hD s hs κ V hV lam ?_ hl1 _
  rcases hlam with h | h
  · exact Or.inl (hfree h)
  · exact Or.inr h

end T10

end
end


-- ===== T10/Step3 =====
section

/-! # Theorem 10, part Step3: closure of one-bit oracles and the per-step hypothesis -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle L12
open scoped Kronecker

noncomputable section

namespace T10

variable {R D : ℕ} {X : Type} [Fintype X] [DecidableEq X]

theorem OneBit.mono {f f' : Prop} (hf : f' → f) {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) :
    OneBit f' M := by
  obtain ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, hfree, hMe⟩ := hM
  exact ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, fun h => hfree (hf h), hMe⟩

theorem OneBit.const (U : Matrix X X ℂ) (hU : U ∈ Matrix.unitaryGroup X ℂ) (f : Prop) :
    OneBit (R := R) (D := D) f (fun _ => U) := by
  refine ⟨Unit, X, inferInstance, inferInstance, inferInstance, inferInstance,
    (Equiv.punitProd X).symm, fun _ => none, fun _ _ => U, fun _ _ => hU, fun _ _ => rfl, ?_⟩
  intro h; ext x x'; simp [bmat, Equiv.punitProd]

theorem OneBit.reindex {X' : Type} [Fintype X'] [DecidableEq X'] {f : Prop}
    {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) (g : X' ≃ X) :
    OneBit f (fun h => (M h).submatrix g g) := by
  obtain ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, hfree, hMe⟩ := hM
  refine ⟨A, Y, i1, i2, i3, i4, g.trans e, κ, V, hV, hfree, fun h => ?_⟩
  beta_reduce; rw [hMe h, Matrix.submatrix_submatrix]; rfl

theorem OneBit.kron (w : ℕ) {f : Prop} {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) :
    OneBit f (fun h => M h ⊗ₖ (1 : Matrix (Fin w) (Fin w) ℂ)) := by
  obtain ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, hfree, hMe⟩ := hM
  refine ⟨A, Y × Fin w, i1, i2, inferInstance, inferInstance,
    (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc A Y (Fin w)), κ,
    fun a c => V a c ⊗ₖ (1 : Matrix (Fin w) (Fin w) ℂ),
    fun a c => kronecker_mem_unitary (hV a c) (one_mem _), hfree, fun h => ?_⟩
  ext ⟨x, i⟩ ⟨x', i'⟩
  beta_reduce
  rw [hMe h]
  simp only [bmat, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply]
  split_ifs <;> simp

theorem OneBit.star' {f : Prop} {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) :
    OneBit f (fun h => star (M h)) := by
  obtain ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, hfree, hMe⟩ := hM
  refine ⟨A, Y, i1, i2, i3, i4, e, κ, fun a c => star (V a c),
    fun a c => Unitary.star_mem (hV a c), hfree, fun h => ?_⟩
  ext x x'
  beta_reduce
  rw [hMe h]
  simp only [bmat, Matrix.star_apply, Matrix.submatrix_apply, Matrix.of_apply]
  by_cases hx : (e x).1 = (e x').1
  · rw [if_pos hx.symm, if_pos hx, hx]
  · rw [if_neg (Ne.symm hx), if_neg hx, star_zero]

theorem OneBit.ite' (adj : Bool) {f : Prop} {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) :
    OneBit f (fun h => if adj then star (M h) else M h) := by
  cases adj
  · simpa using hM
  · simpa using hM.star'

theorem OneBit.controlled' {f : Prop} {M : Hs R D → Matrix X X ℂ} (hM : OneBit f M) :
    OneBit f (fun h => controlled (M h)) := by
  obtain ⟨A, Y, i1, i2, i3, i4, e, κ, V, hV, hfree, hMe⟩ := hM
  refine ⟨Bool × A, Y, inferInstance, inferInstance, i3, i4,
    ((Equiv.refl Bool).prodCongr e).trans (Equiv.prodAssoc Bool A Y).symm,
    fun p => if p.1 then κ p.2 else none, fun p c => if p.1 then V p.2 c else 1,
    fun p c => by by_cases hp : p.1 <;> simp [hp, hV, one_mem], fun hf p => by
      by_cases hp : p.1 <;> simp [hp, hfree hf], fun h => ?_⟩
  ext ⟨b, x⟩ ⟨b', x'⟩
  beta_reduce
  rw [hMe h]
  simp only [controlled, bmat, Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.prodAssoc_symm_apply]
  by_cases hb : b = b'
  · subst hb
    cases b
    · simp only [if_true, Bool.false_eq_true, if_false, Matrix.one_apply, Prod.mk.injEq, true_and]
      by_cases hx : x = x'
      · subst hx; simp
      · have : e x ≠ e x' := fun h' => hx (e.injective h')
        by_cases ha : (e x).1 = (e x').1
        · have hy : (e x).2 ≠ (e x').2 := fun h' => this (Prod.ext ha h')
          simp [hx, ha, hy]
        · simp [hx, ha]
    · simp
  · simp [hb]

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]

theorem OneBit.step (O : Hs R D → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (hO : ∀ k, OneBit (weight k = 0) (fun h => O h k)) (step : FiniteOracleStep J ctl I) :
    OneBit (stepW weight step = 0) (fun h => step.mat (O h)) := by
  cases step with
  | known U => exact OneBit.const _ U.2 _
  | query k adj w layout =>
      exact ((((hO k).ite' adj).kron w).reindex layout)
  | controlledQuery k hk adj w layout =>
      exact ((((hO k).ite' adj).kron w).controlled'.reindex layout)

/-- The per-step hypothesis of `jlaw_pot`. -/
theorem step_hyp (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (lam : ℝ) (hlam : 1 + 4 * (s - 1) / Real.sqrt D ≤ lam)
    (O : Hs R D → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (hO : ∀ k, OneBit (weight k = 0) (fun h => O h k)) (step : FiniteOracleStep J ctl I)
    (Φ : EuclideanSpace ℂ (Hs R D × I)) :
    ‖hA (Bm R D s) (jAct (fun h => step.mat (O h)) Φ)‖ ≤
      lam ^ stepW weight step * ‖hA (Bm R D s) Φ‖ := by
  have hl1 : 1 ≤ lam := by
    have : 0 ≤ 4 * (s - 1) / Real.sqrt D := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    linarith
  rw [hA_eq, hA_eq]
  refine onebit_step hD s hs _ _ (OneBit.step O weight hO step) _ ?_ (one_le_pow₀ hl1) Φ
  by_cases h0 : stepW weight step = 0
  · exact Or.inl h0
  · right
    exact hlam.trans (le_self_pow₀ hl1 h0)

end T10

end
end


-- ===== T10/Inst0 =====
section

/-! # Theorem 10, part Inst0: the hard instances (shared definitions) -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12

noncomputable section

namespace T10

/-- Index set of the history system for the FRD circuit with `R` blocks on `Fin D × Bool`. -/
abbrev Pt (R D : ℕ) := Fin (3 * (3 * R)) × (Fin D × Bool)

/-- Dimension. -/
abbrev NN (R D : ℕ) : ℕ := Fintype.card (Pt R D)

/-- The start point `|clock 0, 0, false⟩`. -/
def p0 (R D : ℕ) (hR : 0 < R) (hD : 0 < D) : Pt R D := (⟨0, by omega⟩, (⟨0, hD⟩, false))

theorem NN_pos (R D : ℕ) (hR : 0 < R) (hD : 0 < D) : 0 < NN R D :=
  Fintype.card_pos_iff.mpr ⟨p0 R D hR hD⟩

/-- Enumeration of `Pt` sending `p0` to `0`. -/
def eN (R D : ℕ) (hR : 0 < R) (hD : 0 < D) : Pt R D ≃ Fin (NN R D) :=
  (Fintype.equivFin (Pt R D)).trans
    (Equiv.swap (Fintype.equivFin (Pt R D) (p0 R D hR hD)) ⟨0, NN_pos R D hR hD⟩)

theorem eN_p0 (R D : ℕ) (hR : 0 < R) (hD : 0 < D) : eN R D hR hD (p0 R D hR hD) = ⟨0, NN_pos R D hR hD⟩ := by
  simp [eN]

/-- The instance matrix for input string `y`. -/
def AN (R D : ℕ) (hR : 0 < R) (hD : 0 < D) (kappa : ℝ) (y : Fin R × Fin D → Bool) :
    Matrix (Fin (NN R D)) (Fin (NN R D)) ℂ :=
  (historyA (frdGates y) kappa).submatrix (eN R D hR hD).symm (eN R D hR hD).symm

/-- The right-hand side `|0⟩`. -/
def bN (R D : ℕ) (hR : 0 < R) (hD : 0 < D) : EuclideanSpace ℂ (Fin (NN R D)) :=
  EuclideanSpace.single ⟨0, NN_pos R D hR hD⟩ 1

/-- Query weights of the complexity measure. -/
def wt1 : Fin 5 → ℕ := fun k => if k = 4 then 0 else 1

end T10

end
end


-- ===== T10/OraclesA =====
section

/-! # Theorem 10, part OraclesA: generic permutation oracles -/

open Matrix QAlgorithms

noncomputable section

namespace T10

section pm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The permutation matrix of `π`: `|c⟩ ↦ |π c⟩`. -/
def pmat (π : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun a c => if a = π c then 1 else 0

theorem pmat_unitary (π : Equiv.Perm ι) : pmat π ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a c
  simp only [pmat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm a)]
  · by_cases hac : a = c
    · subst hac; simp
    · have : c ≠ π (π.symm a) := by simpa using Ne.symm hac
      simp [hac, Ne.symm hac]
  · intro x _ hx
    have : a ≠ π x := fun h => hx (by simp [h])
    simp [this]
  · simp

theorem act_pmat_ket (π : Equiv.Perm ι) (x : ι) : act (pmat π) (ket x) = ket (π x) := by
  ext a
  simp only [act, ket, pmat, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.toLp_apply,
    PiLp.single_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

end pm

section bits

theorem natToBits_inj {n j k : ℕ} (hj : j < 2 ^ n) (hk : k < 2 ^ n)
    (h : natToBits n j = natToBits n k) : j = k := by
  unfold natToBits at h
  have := congrArg Fin.val ((bitsEquivFin n).symm.injective h)
  simpa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] using this

theorem bitsToNat_natToBits {n j : ℕ} (hj : j < 2 ^ n) : bitsToNat (natToBits n j) = j := by
  rw [← bitsEquivFin_apply]; simp [natToBits, Nat.mod_eq_of_lt hj]

theorem fin_lt_pow_clog {N : ℕ} (j : Fin N) : (j : ℕ) < 2 ^ Nat.clog 2 N :=
  lt_of_lt_of_le j.2 (Nat.le_pow_clog one_lt_two N)

theorem append_inj {m k : ℕ} {a a' : Qubits m} {b b' : Qubits k}
    (h : (Fin.append a b : Qubits (m + k)) = Fin.append a' b') : a = a' ∧ b = b' := by
  have := congrArg (qubitsAppendEquiv m k) h
  have e : ∀ (u : Qubits m) (v : Qubits k), qubitsAppendEquiv m k (Fin.append u v) = (u, v) :=
    fun u v => (qubitsAppendEquiv m k).apply_symm_apply (u, v)
  rw [e, e] at this
  exact Prod.mk.inj this

/-- The encoding of a pair of indices on two `n`-qubit registers. -/
def f2 (N : ℕ) : Fin N × Fin N ↪ Qubits (Nat.clog 2 N + Nat.clog 2 N) where
  toFun p := Fin.append (natToBits (Nat.clog 2 N) p.1) (natToBits (Nat.clog 2 N) p.2)
  inj' := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    obtain ⟨h1, h2⟩ := append_inj h
    have e1 := natToBits_inj (fin_lt_pow_clog j) (fin_lt_pow_clog j') h1
    have e2 := natToBits_inj (fin_lt_pow_clog k) (fin_lt_pow_clog k') h2
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext e1, Fin.ext e2⟩

theorem f2_apply (N : ℕ) (j k : Fin N) :
    f2 N (j, k) = Fin.append (natToBits (Nat.clog 2 N) j) (natToBits (Nat.clog 2 N) k) := rfl

end bits

section col

/-- The column/row oracle built from a family of permutations. -/
def colO {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) :
    Matrix (Qubits (Nat.clog 2 N + Nat.clog 2 N)) (Qubits (Nat.clog 2 N + Nat.clog 2 N)) ℂ :=
  pmat (Equiv.Perm.viaFintypeEmbedding (Equiv.prodShear (Equiv.refl (Fin N)) σ) (f2 N))

theorem colO_unitary {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) :
    colO σ ∈ Matrix.unitaryGroup _ ℂ := pmat_unitary _

theorem colO_spec {N d : ℕ} (hdN : d ≤ N) (σ : Fin N → Equiv.Perm (Fin N))
    (A : Matrix (Fin N) (Fin N) ℂ)
    (hcov : ∀ j k, A k j ≠ 0 → ∃ l : Fin d, σ j (Fin.castLE hdN l) = k) :
    IsColumnOracle A d (colO σ) := by
  refine ⟨colO_unitary σ, fun j l => σ j (Fin.castLE hdN l), fun j => ?_, hcov, fun j l => ?_⟩
  · exact (σ j).injective.comp (Fin.castLE_injective hdN)
  · have e1 : ket2 (Nat.clog 2 N) j l = ket (f2 N (j, Fin.castLE hdN l)) := rfl
    have e2 : ket2 (Nat.clog 2 N) j (σ j (Fin.castLE hdN l)) =
        ket (f2 N (j, σ j (Fin.castLE hdN l))) := rfl
    rw [e1, e2, colO, act_pmat_ket, Equiv.Perm.viaFintypeEmbedding_apply_image]
    rfl

/-- Any injective list `Fin m → Fin N` extends to a permutation. -/
theorem exists_perm_extend {m N : ℕ} (hmN : m ≤ N) (g : Fin m → Fin N) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin N), ∀ l, σ (Fin.castLE hmN l) = g l := by
  classical
  let e1 : {x : Fin N // (x : ℕ) < m} ≃ Fin m :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun l => ⟨Fin.castLE hmN l, l.2⟩
      left_inv := fun x => rfl
      right_inv := fun l => rfl }
  let e2 : Fin m ≃ {x : Fin N // x ∈ Set.range g} := Equiv.ofInjective g hg
  refine ⟨(e1.trans e2).extendSubtype, fun l => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem (e1.trans e2) _ l.2]
  rfl

end col

section ent

/-- Add `c a` (xor) into the last `b` qubits, where `a` is the first `m` qubits. -/
def addPerm (m b : ℕ) (c : Qubits m → Qubits b) : Equiv.Perm (Qubits (m + b)) :=
  (qubitsAppendEquiv m b).trans
    (((Equiv.prodShear (Equiv.refl _) (fun a => Equiv.addRight (c a)))).trans
      (qubitsAppendEquiv m b).symm)

theorem addPerm_append (m b : ℕ) (c : Qubits m → Qubits b) (a : Qubits m) (z : Qubits b) :
    addPerm m b c (Fin.append a z) = Fin.append a (z + c a) := by
  have e : qubitsAppendEquiv m b (Fin.append a z) = (a, z) :=
    (qubitsAppendEquiv m b).apply_symm_apply (a, z)
  simp only [addPerm, Equiv.trans_apply, e]
  rfl

theorem addO_entry {N b : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (dec : Qubits b → ℂ)
    (c : Qubits (Nat.clog 2 N + Nat.clog 2 N) → Qubits b)
    (hc : ∀ j k, dec (c (f2 N (j, k))) = A j k) :
    IsEntryOracle A dec (pmat (addPerm _ b c)) := by
  refine ⟨pmat_unitary _, fun j k => c (f2 N (j, k)), hc, fun j k z => ?_⟩
  rw [act_pmat_ket, addPerm_append]
  rfl

theorem addO_onebit {R D m b : ℕ} (f : Prop) (κ : Qubits m → Option (Fin R × Fin D))
    (cw : Qubits m → Bool → Qubits b) (hf : f → ∀ a, κ a = none) :
    OneBit f (fun h : L12.Hs R D => pmat (addPerm m b (fun a => cw a (bitc (κ a) h)))) := by
  refine ⟨Qubits m, Qubits b, inferInstance, inferInstance, inferInstance, inferInstance,
    qubitsAppendEquiv m b, κ, fun a c => pmat (Equiv.addRight (cw a c)),
    fun a c => pmat_unitary _, hf, fun h => ?_⟩
  ext z z'
  simp only [bmat, pmat, Matrix.submatrix_apply, Matrix.of_apply, addPerm, Equiv.trans_apply,
    Equiv.eq_symm_apply, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addRight,
    Prod.ext_iff]
  by_cases h1 : (qubitsAppendEquiv m b z).1 = (qubitsAppendEquiv m b z').1
  · rw [if_pos h1, h1]; simp only [true_and]
    rfl
  · rw [if_neg h1]; simp [h1]

end ent

section prep

theorem one_prep {N : ℕ} (hN : 0 < N) :
    LinearSystemAccess.IsWorkspaceStatePrep (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℂ))
      (1 : Matrix (Qubits (Nat.clog 2 N + 0)) (Qubits (Nat.clog 2 N + 0)) ℂ) := by
  refine ⟨hN, by simp, one_mem _, ket (fun _ => false), by simp [IsState, ket], fun z => ?_⟩
  have hnorm : normalizedVec (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℂ)) =
      EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℂ) := by
    simp [normalizedVec]
  have hg : (ket (fun _ => false) : EuclideanSpace ℂ (Qubits 0))
      (qubitsAppendEquiv (Nat.clog 2 N) 0 z).2 = 1 := by
    simp only [ket, PiLp.single_apply]
    rw [if_pos (Subsingleton.elim _ _)]
  rw [hg, mul_one, hnorm]
  have hz : z = (fun _ => false) ↔ (qubitsAppendEquiv (Nat.clog 2 N) 0 z).1 = (fun _ => false) := by
    constructor
    · rintro rfl; rfl
    · intro h
      apply (qubitsAppendEquiv (Nat.clog 2 N) 0).injective
      exact Prod.ext h (Subsingleton.elim _ _)
  have hb : ∀ u : Qubits (Nat.clog 2 N), bitsToNat u = 0 ↔ u = fun _ => false := by
    intro u
    have h0 : bitsToNat (fun _ : Fin (Nat.clog 2 N) => false) = 0 := by simp [bitsToNat]
    rw [← h0, ← bitsEquivFin_apply, ← bitsEquivFin_apply, Fin.val_inj,
      (bitsEquivFin _).apply_eq_iff_eq]
  simp only [act, Matrix.one_mulVec, zeroKet, ket, padState, PiLp.toLp_apply,
    PiLp.single_apply]
  by_cases h : z = fun _ => false
  · have h' := hz.mp h
    rw [if_pos h, dif_pos (by rw [(hb _).mpr h']; exact hN)]
    simp [Fin.ext_iff, (hb _).mpr h']
  · have h' : ¬ (qubitsAppendEquiv (Nat.clog 2 N) 0 z).1 = fun _ => false := fun h'' => h (hz.mpr h'')
    rw [if_neg h]
    split_ifs with h3 h4
    · exfalso; apply h'; rw [← hb]; simpa [Fin.ext_iff] using h4
    · rfl
    · rfl

end prep

end T10

end
end


-- ===== T10/OraclesB =====
section

/-! # Theorem 10, part OraclesB: sparsity patterns and entry keys of the hard instances -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12

noncomputable section

namespace T10

/-- Extending `D + 1` injective lists to permutations of `Fin (NN R D)`. -/
theorem perms_of_lists (R D : ℕ) (hR : 0 < R) (hD0 : 0 < D) (d : ℕ) (hd1 : D + 1 ≤ d)
    (hdN : d ≤ NN R D) (ν : Pt R D → Fin (D + 1) → Pt R D) (hν : ∀ p, Function.Injective (ν p)) :
    ∃ σ : Fin (NN R D) → Equiv.Perm (Fin (NN R D)), ∀ j k,
      (∃ l, ν ((eN R D hR hD0).symm j) l = (eN R D hR hD0).symm k) →
        ∃ l : Fin d, σ j (Fin.castLE hdN l) = k := by
  have hDN : D + 1 ≤ NN R D := hd1.trans hdN
  have hg : ∀ j : Fin (NN R D), Function.Injective
      (fun l => eN R D hR hD0 (ν ((eN R D hR hD0).symm j) l)) :=
    fun j => (eN R D hR hD0).injective.comp (hν _)
  choose σ hσ using fun j => exists_perm_extend hDN _ (hg j)
  refine ⟨σ, fun j k ⟨l, hl⟩ => ⟨Fin.castLE hd1 l, ?_⟩⟩
  have e : Fin.castLE hdN (Fin.castLE hd1 l) = Fin.castLE hDN l := rfl
  rw [e, hσ j l]
  simp only [hl, Equiv.apply_symm_apply]

theorem row_perms (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (hD0 : 0 < D)
    (kappa : ℝ) (d : ℕ) (hd1 : D + 1 ≤ d) (hdN : d ≤ NN R D) :
    ∃ σ : Fin (NN R D) → Equiv.Perm (Fin (NN R D)), ∀ (h : Hs R D) j k,
      (AN R D hR hD0 kappa (yIn h)).transpose k j ≠ 0 → ∃ l : Fin d, σ j (Fin.castLE hdN l) = k := by
  obtain ⟨ν, hν⟩ := (lemma_13 R D hR hD hDeven kappa).2.1
  let y0 := yIn (fun _ : Fin R => (⟨0, hD0⟩ : Fin D))
  obtain ⟨σ, hσ⟩ := perms_of_lists R D hR hD0 d hd1 hdN ν (hν y0 (yIn_mem _)).1
  refine ⟨σ, fun h j k hjk => hσ j k ?_⟩
  exact (hν (yIn h) (yIn_mem h)).2 _ _ hjk

theorem col_perms (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (hD0 : 0 < D)
    (kappa : ℝ) (d : ℕ) (hd1 : D + 1 ≤ d) (hdN : d ≤ NN R D) :
    ∃ σ : Fin (NN R D) → Equiv.Perm (Fin (NN R D)), ∀ (h : Hs R D) j k,
      (AN R D hR hD0 kappa (yIn h)).conjTranspose.transpose k j ≠ 0 →
        ∃ l : Fin d, σ j (Fin.castLE hdN l) = k := by
  obtain ⟨ν, hν⟩ := (lemma_13 R D hR hD hDeven kappa).2.2.1
  let y0 := yIn (fun _ : Fin R => (⟨0, hD0⟩ : Fin D))
  obtain ⟨σ, hσ⟩ := perms_of_lists R D hR hD0 d hd1 hdN ν (hν y0 (yIn_mem _)).1
  refine ⟨σ, fun h j k hjk => hσ j k ?_⟩
  refine (hν (yIn h) (yIn_mem h)).2 _ _ ?_
  intro h0
  apply hjk
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, AN, Matrix.submatrix_apply, h0,
    star_zero]

theorem entry_keys (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (hD0 : 0 < D)
    (kappa : ℝ) :
    ∃ kf : Fin (NN R D) → Fin (NN R D) → Option (Fin R × Fin D), ∀ (h : Hs R D) j k,
      AN R D hR hD0 kappa (yIn h) j k = AN R D hR hD0 kappa (fun _ => bitc (kf j k) h) j k := by
  choose kf hkf using (lemma_13 R D hR hD hDeven kappa).2.2.2
  refine ⟨fun j k => kf ((eN R D hR hD0).symm j) ((eN R D hR hD0).symm k), fun h j k => ?_⟩
  simp only [AN, Matrix.submatrix_apply]
  apply hkf
  intro k0 hk0
  rw [hk0]
  rfl

end T10

end
end


-- ===== T10/Oracles =====
section

/-! # Theorem 10, part Oracles: sparse-access oracles for the hard instances -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12

noncomputable section

namespace T10

theorem oracles_exist (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (kappa : ℝ) (d : ℕ)
    (hd1 : D + 1 ≤ d) (hdN : d ≤ NN R D) :
    ∃ (b : ℕ) (decode : Qubits b → ℂ)
      (O : Hs R D → (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters (NN R D) b 0 k)
        (OptimalQLSP.OracleRegisters (NN R D) b 0 k) ℂ),
      (∀ h, LinearSystemAccess.IsTwoSidedSparseAccess
        (AN R D hR (by omega) kappa (yIn h)) d decode (O h 0) (O h 2) (O h 1) (O h 3)) ∧
      (∀ h, LinearSystemAccess.IsWorkspaceStatePrep (bN R D hR (by omega)) (O h 4)) ∧
      ∀ k, OneBit (wt1 k = 0) (fun h => O h k) := by
  have hD0 : 0 < D := by omega
  obtain ⟨σr, hσr⟩ := row_perms R D hR hD hDeven hD0 kappa d hd1 hdN
  obtain ⟨σc, hσc⟩ := col_perms R D hR hD hDeven hD0 kappa d hd1 hdN
  obtain ⟨kf, hkf⟩ := entry_keys R D hR hD hDeven hD0 kappa
  obtain ⟨ι⟩ : Nonempty ((Bool × Fin (NN R D) × Fin (NN R D) × Bool) ↪
      Qubits (Fintype.card (Bool × Fin (NN R D) × Fin (NN R D) × Bool))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_two_pow_self.le
  let A := AN R D hR hD0 kappa
  let val : Bool × Fin (NN R D) × Fin (NN R D) × Bool → ℂ := fun t =>
    if t.1 then star (A (fun _ => t.2.2.2) t.2.2.1 t.2.1) else A (fun _ => t.2.2.2) t.2.1 t.2.2.1
  let dec := Function.extend ι val 0
  have hdec : ∀ t, dec (ι t) = val t := fun t => ι.injective.extend_apply _ _ _
  let κ1 := Function.extend (f2 (NN R D)) (fun p => kf p.1 p.2) (fun _ => none)
  let κ3 := Function.extend (f2 (NN R D)) (fun p => kf p.2 p.1) (fun _ => none)
  let cw1 : Qubits _ → Bool → Qubits _ := fun a c =>
    Function.extend (f2 (NN R D)) (fun p => ι (false, p.1, p.2, c)) 0 a
  let cw3 : Qubits _ → Bool → Qubits _ := fun a c =>
    Function.extend (f2 (NN R D)) (fun p => ι (true, p.1, p.2, c)) 0 a
  have hf2 : ∀ {β : Type} (g : Fin (NN R D) × Fin (NN R D) → β) e j k,
      Function.extend (f2 (NN R D)) g e (f2 (NN R D) (j, k)) = g (j, k) :=
    fun g e j k => (f2 (NN R D)).injective.extend_apply _ _ _
  let O1 : Hs R D → Matrix _ _ ℂ := fun h => pmat (addPerm _ _ (fun a => cw1 a (bitc (κ1 a) h)))
  let O3 : Hs R D → Matrix _ _ ℂ := fun h => pmat (addPerm _ _ (fun a => cw3 a (bitc (κ3 a) h)))
  refine ⟨_, dec, fun h k => match k with
    | ⟨0, _⟩ => colO σr
    | ⟨1, _⟩ => O1 h
    | ⟨2, _⟩ => colO σc
    | ⟨3, _⟩ => O3 h
    | ⟨4, _⟩ => (1 : Matrix _ _ ℂ)
    | ⟨n + 5, hn⟩ => absurd hn (by omega), fun h => ?_, fun h => ?_, fun k => ?_⟩
  · refine ⟨NN_pos R D hR hD0, by omega, hdN, colO_spec hdN σr _ (hσr h), ?_,
      colO_spec hdN σc _ (hσc h), ?_⟩
    · refine addO_entry _ _ _ (fun j k => ?_)
      simp only [κ1, cw1, hf2, hdec, val]
      exact (hkf h j k).symm
    · refine addO_entry _ _ _ (fun j k => ?_)
      simp only [κ3, cw3, hf2, hdec, val, if_true, Matrix.conjTranspose_apply]
      exact congrArg star (hkf h k j).symm
  · exact one_prep (NN_pos R D hR hD0)
  · fin_cases k
    · exact OneBit.const _ (colO_unitary _) _
    · exact addO_onebit _ κ1 cw1 (fun hf => absurd hf (by decide))
    · exact OneBit.const _ (colO_unitary _) _
    · exact addO_onebit _ κ3 cw3 (fun hf => absurd hf (by decide))
    · exact OneBit.const _ (one_mem _) _

end T10

end
end


-- ===== T10/Lower =====
section

/-! # Theorem 10, part Lower: trace-norm Hölder for diagonal observables and the per-instance lower bound -/

open Matrix QAlgorithms
open scoped MatrixOrder ComplexOrder ComplexConjugate

noncomputable section

namespace T10

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem psd_diag_bound (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (m : ι → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    |∑ i, m i * (P i i).re| ≤ P.trace.re := by
  have hd : ∀ i, 0 ≤ (P i i).re := fun i => by
    have := hP.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  rw [Matrix.trace, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul, abs_of_nonneg (hd i)]
  simp only [Matrix.diag]
  nlinarith [hm i, hd i, abs_nonneg (m i)]

theorem holder_diag (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (m : ι → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    |∑ i, m i * (X i i).re| ≤ traceNorm X := by
  have hsa : IsSelfAdjoint X := hX
  set S := cfc (fun x : ℝ => |x|) X
  have hS : cfc Real.sqrt (Xᴴ * X) = S := by
    rw [hX.eq, show X * X = cfc (fun x : ℝ => x ^ 2) X by
      rw [cfc_pow (fun x => x) 2 X, cfc_id' ℝ X, sq]]
    rw [← cfc_comp Real.sqrt (fun x : ℝ => x ^ 2) X]
    congr 1
    funext x; simp [Real.sqrt_sq_eq_abs]
  have h1 : (S - X).PosSemidef := by
    have : S - X = cfc (fun x : ℝ => |x| - x) X := by
      rw [cfc_sub (fun x : ℝ => |x|) (fun x => x) X, cfc_id' ℝ X]
    rw [this, ← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg (fun x _ => by simp [le_abs_self])
  have h2 : (S + X).PosSemidef := by
    have : S + X = cfc (fun x : ℝ => |x| + x) X := by
      rw [cfc_add (a := X) (f := fun x : ℝ => |x|) (g := fun x => x), cfc_id' ℝ X]
    rw [this, ← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg (fun x _ => by linarith [neg_abs_le x])
  have b1 := psd_diag_bound _ h1 m hm
  have b2 := psd_diag_bound _ h2 m hm
  have e : ∑ i, m i * (X i i).re =
      (∑ i, m i * ((S + X) i i).re - ∑ i, m i * ((S - X) i i).re) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.sub_re]; ring
  have et : (S + X).trace.re + (S - X).trace.re = 2 * S.trace.re := by
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]; ring
  unfold traceNorm
  rw [hS, e, abs_div, abs_two]
  have := abs_sub (∑ i, m i * ((S + X) i i).re) (∑ i, m i * ((S - X) i i).re)
  linarith

theorem pureDensity_herm (x : EuclideanSpace ℂ ι) : (pureDensity x).IsHermitian := by
  ext a b; simp [pureDensity, mul_comm]

/-- The per-instance lower bound. -/
theorem lower_inst {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A)
    (b : EuclideanSpace ℂ (Fin N)) (hb : b ≠ 0) (succ fail : Matrix (Fin N) (Fin N) ℂ) (eps : ℝ)
    (hsol : OptimalQLSP.IsTraceHeraldedSolution hN A hA b hb succ fail eps)
    (m : Fin N → ℝ) (hm : ∀ i, |m i| ≤ 1) (c : ℝ) (hc : c = 1 ∨ c = -1) (pm : ℝ)
    (hpm : pm ≤ c * ∑ i, m i * ‖linearSystemSolution hN A hA b hb i‖ ^ 2) (hpe : 2 * eps ≤ pm) :
    (pm - 2 * eps) / 2 ≤ c * ∑ i, m i * (succ i i).re := by
  obtain ⟨hps, -, -, -, hp2, htd⟩ := hsol
  set p := succ.trace.re
  set x := linearSystemSolution hN A hA b hb
  have hp0 : 0 < p := by linarith
  set X := (p : ℂ)⁻¹ • succ - pureDensity x
  have hXh : X.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ (pureDensity_herm x)
    have := hps.1
    ext a b'
    have h3 := congrFun (congrFun this a) b'
    simp only [Matrix.conjTranspose_apply] at h3
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul', h3]
    simp [← Complex.ofReal_inv]
  have hH := holder_diag X hXh m hm
  have hTD : traceNorm X ≤ 2 * eps := by
    unfold traceDistance at htd; linarith
  have eX : ∑ i, m i * (X i i).re = p⁻¹ * ∑ i, m i * (succ i i).re - ∑ i, m i * ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e1 : (X i i).re = p⁻¹ * (succ i i).re - ‖x i‖ ^ 2 := by
      simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pureDensity, Matrix.of_apply,
        Complex.sub_re, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul]
      norm_cast
    rw [e1]; ring
  have hab : |∑ i, m i * (X i i).re| ≤ 2 * eps := hH.trans hTD
  rw [eX] at hab
  have key : pm - 2 * eps ≤ c * (p⁻¹ * ∑ i, m i * (succ i i).re) := by
    rcases hc with rfl | rfl
    · have := (abs_le.mp hab).1; linarith
    · have := (abs_le.mp hab).2; linarith
  have hpi : c * (p⁻¹ * ∑ i, m i * (succ i i).re) = p⁻¹ * (c * ∑ i, m i * (succ i i).re) := by ring
  rw [hpi] at key
  have : (pm - 2 * eps) * p ≤ c * ∑ i, m i * (succ i i).re := by
    have := mul_le_mul_of_nonneg_right key hp0.le
    rwa [mul_comm p⁻¹, mul_assoc, inv_mul_cancel₀ hp0.ne', mul_one] at this
  nlinarith
end T10

end
end


-- ===== T10/Inst =====
section

/-! # Theorem 10, part Inst: properties of the hard instances -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12
open scoped Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

namespace T10

theorem specNorm_submatrix_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α α ℂ) (e : β ≃ α) : specNorm (M.submatrix e e) ≤ specNorm M := by
  show ‖M.submatrix e e‖ ≤ ‖M‖
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  set x' : EuclideanSpace ℂ α := WithLp.toLp 2 fun a => x (e.symm a)
  have hx : ‖x'‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h1 := l2_opNorm_mulVec M x'
  rw [← hx]
  refine le_trans (le_of_eq ?_) h1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine (Fintype.sum_equiv e _ _ (fun b => ?_))
  simp only [LinearEquiv.trans_apply, Matrix.toEuclideanLin_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x', PiLp.toLp_apply]
  congr 2
  exact Fintype.sum_equiv e _ _ (fun b' => by simp)

variable {R D : ℕ}

/-- Initial data state `|0, false⟩`. -/
def psi0 (D : ℕ) (hD0 : 0 < D) : Fin D × Bool → ℂ := fun z => if z = (⟨0, hD0⟩, false) then 1 else 0

theorem psi0_norm (hD0 : 0 < D) : ∑ x, ‖psi0 D hD0 x‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (⟨0, hD0⟩, false)]
  · simp [psi0]
  · intro z _ hz; simp [psi0, hz]
  · simp

theorem AN_inv (hR : 0 < R) (hD0 : 0 < D) (kappa : ℝ) (y : Fin R × Fin D → Bool) :
    (AN R D hR hD0 kappa y)⁻¹ = (historyA (frdGates y) kappa)⁻¹.submatrix (eN R D hR hD0).symm
      (eN R D hR hD0).symm := by
  rw [AN, Matrix.inv_submatrix_equiv]

theorem shift_eq (hD0 : 0 < D) (h : Hs R D) (i : Fin R) :
    haveI : NeZero D := ⟨by omega⟩
    shiftFromString (fun j => yIn h (i, j)) = pmat (Equiv.addRight (h i)) := by
  haveI : NeZero D := ⟨by omega⟩
  ext r k
  simp only [shiftFromString, pmat, Matrix.of_apply, yIn, Equiv.coe_addRight, decide_eq_true_eq]
  have : h i = r - k ↔ r = k + h i := by
    constructor
    · intro hh; rw [hh]; abel
    · intro hh; rw [hh]; abel
  by_cases hh : h i = r - k
  · rw [if_pos hh]; exact (if_pos (this.mp hh)).symm
  · rw [if_neg hh]; exact (if_neg (fun h' => hh (this.mpr h'))).symm

def msbPerm (D : ℕ) : Equiv.Perm (Fin D × Bool) where
  toFun q := (q.1, xor q.2 (decide (D / 2 ≤ q.1.val)))
  invFun q := (q.1, xor q.2 (decide (D / 2 ≤ q.1.val)))
  left_inv q := by simp
  right_inv q := by simp

theorem msb_eq : msbGate D = pmat (msbPerm D) := by
  ext p q
  simp only [msbGate, pmat, Matrix.of_apply, msbPerm, Equiv.coe_fn_mk, Prod.ext_iff]

theorem frdGates_unitary (hD0 : 0 < D) (h : Hs R D) (g : Fin (3 * R)) :
    frdGates (yIn h) g ∈ Matrix.unitaryGroup (Fin D × Bool) ℂ := by
  unfold frdGates
  simp only
  rw [shift_eq hD0]
  split_ifs
  · exact kronecker_mem_unitary (pmat_unitary _) (one_mem _)
  · rw [msb_eq]; exact pmat_unitary _
  · exact kronecker_mem_unitary (Unitary.star_mem (pmat_unitary _)) (one_mem _)

theorem inst_norms (hR : 0 < R) (hD : 2 ≤ D) (kappa : ℝ) (hk : 2 < kappa) (h : Hs R D) :
    IsUnit (AN R D hR (by omega) kappa (yIn h)) ∧ specNorm (AN R D hR (by omega) kappa (yIn h)) ≤ 1 ∧
      specNorm (AN R D hR (by omega) kappa (yIn h))⁻¹ ≤ kappa := by
  have hL : 0 < 3 * R := by omega
  obtain ⟨-, h2, h3, h4, -⟩ := lemma_11 (3 * R) hL (frdGates (yIn h))
    (frdGates_unitary (by omega) h) (psi0 D (by omega)) (psi0_norm (by omega)) kappa hk
  refine ⟨?_, (specNorm_submatrix_le _ _).trans h2, ?_⟩
  · rw [AN, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self,
      ← Matrix.isUnit_iff_isUnit_det]; exact h3
  · rw [AN_inv]; exact (specNorm_submatrix_le _ _).trans h4

end T10

namespace T10

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12

variable {R D : ℕ}

theorem inst_sparse (hR : 0 < R) (hD : 2 ≤ D) (heven : Even D) (kappa : ℝ) (d : ℕ) (hd : D + 1 ≤ d)
    (h : Hs R D) : IsSparse (AN R D hR (by omega) kappa (yIn h)) d := by
  obtain ⟨-, ⟨ν, hν⟩, ⟨νc, hνc⟩, -⟩ := lemma_13 R D hR hD heven kappa
  have hD0 : 0 < D := by omega
  set e := eN R D hR hD0
  constructor
  · intro j
    refine le_trans ?_ hd
    have hsub : (Finset.univ.filter fun k => AN R D hR hD0 kappa (yIn h) j k ≠ 0) ⊆
        Finset.univ.image (fun l => e (ν (e.symm j) l)) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      simp only [AN, Matrix.submatrix_apply] at hk'
      obtain ⟨l, hl⟩ := (hν (yIn h) (yIn_mem h)).2 (e.symm j) (e.symm k) hk'
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hl]; simp [e]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · intro k
    refine le_trans ?_ hd
    have hsub : (Finset.univ.filter fun j => AN R D hR hD0 kappa (yIn h) j k ≠ 0) ⊆
        Finset.univ.image (fun l => e (νc (e.symm k) l)) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [AN, Matrix.submatrix_apply] at hj'
      obtain ⟨l, hl⟩ := (hνc (yIn h) (yIn_mem h)).2 (e.symm k) (e.symm j) hj'
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hl]; simp [e]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

attribute [local instance] Classical.propDecidable in
/-- The score of an output point. -/
def sc (p : Pt R D) : ℝ :=
  if IsMiddleClock p.1 ∧ p.2.1.val = 0 then (if p.2.2 then -1 else 1) else 0

theorem sc_abs (p : Pt R D) : |sc p| ≤ 1 := by
  unfold sc; split_ifs <;> simp

theorem bN_eq (hR : 0 < R) (hD0 : 0 < D) (x : Fin (NN R D)) :
    bN R D hR hD0 x = historyB (L := 3 * R) (by omega) (psi0 D hD0) ((eN R D hR hD0).symm x) := by
  have key : (eN R D hR hD0).symm x = p0 R D hR hD0 ↔ x = ⟨0, NN_pos R D hR hD0⟩ := by
    rw [Equiv.symm_apply_eq, eN_p0]
  simp only [bN, historyB, psi0]
  by_cases hx : x = ⟨0, NN_pos R D hR hD0⟩
  · have := key.mpr hx
    rw [this]; subst hx; simp [p0]
  · have hne : (eN R D hR hD0).symm x ≠ p0 R D hR hD0 := fun h' => hx (key.mp h')
    rw [EuclideanSpace.single_apply, if_neg hx]
    split_ifs with h1 h2
    · exfalso; apply hne; rw [Prod.ext_iff]; exact ⟨h1, h2⟩
    · rfl
    · rfl

end T10

end
end


-- ===== T10/Inst2 =====
section

/-! # Theorem 10, part Inst2: the score correlation of the ideal solution -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12

noncomputable section

namespace T10

attribute [local instance] Classical.propDecidable

variable {R D : ℕ}

theorem chiR_sq (h : Hs R D) : chiR h * chiR h = 1 := by
  rw [chiR, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => by split_ifs <;> norm_num)

theorem inst_corr (hR : 0 < R) (hD : 2 ≤ D) (heven : Even D) (kappa : ℝ) (hk : 2 < kappa) (h : Hs R D)
    (hA : IsUnit (AN R D hR (by omega) kappa (yIn h))) (hb : bN R D hR (by omega) ≠ 0) :
    (1 - 2 / kappa) ^ (12 * R) / 3 ≤ chiR h * ∑ x, sc ((eN R D hR (by omega)).symm x) *
      ‖linearSystemSolution (NN_pos R D hR (by omega)) (AN R D hR (by omega) kappa (yIn h)) hA
        (bN R D hR (by omega)) hb x‖ ^ 2 := by
  have hD0 : 0 < D := by omega
  have hL : 0 < 3 * R := by omega
  set e := eN R D hR hD0
  set G := frdGates (yIn h)
  set H := historyA G kappa
  set v := H⁻¹ *ᵥ historyB hL (psi0 D hD0) with hv
  obtain ⟨-, -, hHu, -, hmid, hprop⟩ := lemma_11 (3 * R) hL G (frdGates_unitary hD0 h)
    (psi0 D hD0) (psi0_norm hD0) kappa hk
  have hcirc := (lemma_13 R D hR hD heven kappa).1 (yIn h) (yIn_mem h)
  set F := frdValue (yIn h)
  -- the unnormalised solution
  set w : EuclideanSpace ℂ (Fin (NN R D)) := WithLp.toLp 2 fun x => v (e.symm x)
  have hw : act (AN R D hR hD0 kappa (yIn h))⁻¹ (bN R D hR hD0) = w := by
    ext x
    simp only [act, AN_inv, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, PiLp.toLp_apply, w, hv]
    refine Fintype.sum_equiv e.symm _ _ (fun x' => ?_)
    rw [bN_eq]
  set S := ∑ p, ‖v p‖ ^ 2
  have hwn : ‖w‖ ^ 2 = S := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  -- S > 0
  have hS : 0 < S := by
    rcases (Finset.sum_nonneg (fun p _ => by positivity) : (0 : ℝ) ≤ S).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have hv0 : v = 0 := by
        funext p
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => by positivity)).mp h1.symm p
          (Finset.mem_univ _)
        simpa using this
      have hB : historyB hL (psi0 D hD0) = H *ᵥ v := by
        rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHu),
          Matrix.one_mulVec]
      have := congrFun hB (p0 R D hR hD0)
      rw [hv0, Matrix.mulVec_zero] at this
      simp [historyB, psi0, p0] at this
  -- sign identity
  set sg : ℝ := if F then -1 else 1
  have hsc : ∀ p, sc p * ‖v p‖ ^ 2 = sg * (if IsMiddleClock p.1 then ‖v p‖ ^ 2 else 0) := by
    intro p
    classical
    by_cases hm : IsMiddleClock p.1
    · obtain ⟨c, hc⟩ := hprop p.1 hm
      have hvp : v p = c * (if p.2 = (⟨0, hD0⟩, F) then 1 else 0) := by
        have := hc p.2
        rw [show circuitApply G (psi0 D hD0) = _ from hcirc] at this
        exact this
      by_cases hp : p.2 = (⟨0, hD0⟩, F)
      · have : sc p = sg := by
          simp only [sc, sg]; rw [if_pos ⟨hm, by rw [hp]⟩, hp]
        rw [this, if_pos hm]
      · rw [hvp, if_neg hp]; simp
    · simp [sc, hm]
  have hsum : ∑ p, sc p * ‖v p‖ ^ 2 = sg * ∑ p ∈ Finset.univ.filter (fun p : Pt R D => IsMiddleClock p.1),
      ‖v p‖ ^ 2 := by
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => hsc p)
  have hsol : ∀ x, ‖linearSystemSolution (NN_pos R D hR hD0) (AN R D hR hD0 kappa (yIn h)) hA
      (bN R D hR hD0) hb x‖ ^ 2 = S⁻¹ * ‖v (e.symm x)‖ ^ 2 := by
    intro x
    simp only [linearSystemSolution, normalizedVec, hw]
    rw [PiLp.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_pow, hwn]
  simp only [hsol]
  have hre : ∑ x, sc (e.symm x) * (S⁻¹ * ‖v (e.symm x)‖ ^ 2) = S⁻¹ * ∑ p, sc p * ‖v p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv e.symm _ _ (fun x => by ring)
  rw [hre, hsum]
  have hchi : chiR h * sg = 1 := by
    have := frd_signR h
    simp only [sg, F]; rw [this, chiR_sq]
  have hm2 := hmid
  rw [show 4 * (3 * R) = 12 * R by ring] at hm2
  calc (1 - 2 / kappa) ^ (12 * R) / 3 = S⁻¹ * ((1 - 2 / kappa) ^ (12 * R) / 3 * S) := by
        field_simp
    _ ≤ S⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Pt R D => IsMiddleClock p.1), ‖v p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr hS.le)
    _ = chiR h * (S⁻¹ * (sg * ∑ p ∈ Finset.univ.filter (fun p : Pt R D => IsMiddleClock p.1),
          ‖v p‖ ^ 2)) := by
        set M := ∑ p ∈ Finset.univ.filter (fun p : Pt R D => IsMiddleClock p.1), ‖v p‖ ^ 2
        rw [show chiR h * (S⁻¹ * (sg * M)) = (chiR h * sg) * (S⁻¹ * M) by ring, hchi, one_mul]

end T10

end
end


-- ===== T10/Out =====
section

/-! # Theorem 10, part Out: the correlation upper bound for any query program -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle L12
open scoped ComplexConjugate

noncomputable section

namespace T10

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool} {I : Type} [Fintype I] [DecidableEq I]

theorem foldl_max_ge {β : Type*} (f : β → ℕ) (L : List β) (init : ℕ) :
    init ≤ L.foldl (fun M l => max M (f l)) init ∧ ∀ l ∈ L, f l ≤ L.foldl (fun M l => max M (f l)) init := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

theorem leaf_le_worst (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (ρ : Matrix I I ℂ) (l : QueryLeaf I)
    (hl : l ∈ queryProgramLaw O weight P ρ) (hpos : 0 < l.1.2.trace.re) :
    l.2 ≤ worstCaseQueries P O weight ρ := by
  unfold worstCaseQueries
  exact (foldl_max_ge (fun l : QueryLeaf I => l.2) _ 0).2 l
    (List.mem_filter.mpr ⟨hl, by simpa using hpos⟩)

theorem ofReal_lsum {β : Type*} (L : List β) (f : β → ℝ) :
    (((L.map f).sum : ℝ) : ℂ) = (L.map fun x => ((f x : ℝ) : ℂ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem lsum_nonpos (L : List ℝ) (h : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons]
      have := h a (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      linarith

theorem list_re {β : Type*} (L : List β) (f : β → ℂ) :
    ((L.map f).sum).re = (L.map fun x => (f x).re).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- Real-valued norm square as a complex number. -/
theorem pd_diag (v : I → ℂ) (i : I) : pd v i i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pd, Matrix.of_apply]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The diagonal statistic. -/
def diagHom (m : I → ℝ) : Matrix I I ℂ →+ ℂ where
  toFun X := ∑ i, (m i : ℂ) * X i i
  map_zero' := by simp
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]

theorem diagHom_pd (m : I → ℝ) (v : I → ℂ) :
    diagHom m (pd v) = ((∑ i, m i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp [diagHom, pd_diag]

/-- Joint start state. -/
def Phi0 {α : Type} (start : I → ℂ) : EuclideanSpace ℂ (α × I) := WithLp.toLp 2 fun p => start p.2

/-- Success-flag sum of a program. -/
def fsum (O : (k : Fin r) → Matrix (J k) (J k) ℂ) (P : QueryProgram J ctl I) (ρ : Matrix I I ℂ) :
    Matrix I I ℂ :=
  ((queryProgramLaw O (fun _ => 0) P ρ).map
    (fun (leaf : QueryLeaf I) => if leaf.1.1 = true then leaf.1.2 else 0)).sum

theorem fsum_stat {α : Type} [Fintype α] [DecidableEq α]
    (O : α → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (start : I → ℂ) (m : I → ℝ) (h : α) :
    diagHom m (fsum (O h) P (pd start)) =
      (((jlaw O weight P (Phi0 start)).map fun l =>
        if l.1.1 = true then ∑ i, m i * ‖l.1.2 (h, i)‖ ^ 2 else 0).sum : ℝ) := by
  have e1 : diagHom m (fsum (O h) P (pd start)) =
      ((queryProgramLaw (O h) (fun _ => 0) P (pd start)).map fun l =>
        (fun (b : Bool) (_ : ℕ) => if b = true then diagHom m else 0) l.1.1 l.2 l.1.2).sum := by
    rw [fsum, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left (fun l _ => ?_)
    by_cases hb : l.1.1 = true <;> simp [hb]
  rw [e1, law_eq (O h) (fun _ => 0) P (fun b _ => if b = true then diagHom m else 0)]
  set g : Bool × (I → ℂ) → ℝ := fun p => if p.1 = true then ∑ i, m i * ‖p.2 i‖ ^ 2 else 0
  have e2 : ∀ l : (Bool × (I → ℂ)) × ℕ,
      (fun (b : Bool) (_ : ℕ) => if b = true then diagHom m else 0) l.1.1 l.2 (pd l.1.2) =
        ((g l.1 : ℝ) : ℂ) := by
    intro l; by_cases hb : l.1.1 = true <;> simp [g, hb, diagHom_pd]
  simp only [e2]
  rw [← ofReal_lsum]
  congr 1
  have hp := jlaw_proj O weight P (Phi0 start) h
  have hs : sl (Phi0 (α := α) start) h = start := rfl
  rw [hs] at hp
  calc ((vlaw (O h) (fun _ => 0) P start).map fun l => g l.1).sum
      = (((vlaw (O h) (fun _ => 0) P start).map Prod.fst).map g).sum := by rw [List.map_map]; rfl
    _ = (((vlaw (O h) weight P start).map Prod.fst).map g).sum := by rw [vlaw_fst]
    _ = _ := by rw [← hp, List.map_map, List.map_map]; rfl

/-- Leaves beyond the budget carry zero vectors. -/
theorem leaf_zero {α : Type} [Fintype α] [DecidableEq α]
    (O : α → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (P : QueryProgram J ctl I) (start : I → ℂ) (q : ℕ)
    (hq : ∀ h, worstCaseQueries P (O h) weight (pd start) ≤ q)
    (l : (Bool × EuclideanSpace ℂ (α × I)) × ℕ) (hl : l ∈ jlaw O weight P (Phi0 start))
    (hlq : q < l.2) : l.1.2 = 0 := by
  ext ⟨h, i⟩
  set F : Bool → ℕ → (Matrix I I ℂ →+ ℂ) := fun _ n => if q < n then Matrix.traceAddMonoidHom I ℂ else 0
  have hstat := law_eq (O h) weight P F start
  have hL : ∀ l' ∈ queryProgramLaw (O h) weight P (pd start), (F l'.1.1 l'.2 l'.1.2).re ≤ 0 := by
    intro l' hl'
    simp only [F]
    split_ifs with hn
    · by_contra hc
      push Not at hc
      have := leaf_le_worst (O h) weight P (pd start) l' hl' (by simpa using hc)
      have := hq h; omega
    · simp
  have hsum_le : (((queryProgramLaw (O h) weight P (pd start)).map fun l => F l.1.1 l.2 l.1.2).sum).re ≤ 0 := by
    rw [list_re]
    exact lsum_nonpos _ (fun x hx => by
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hx; exact hL l' hl')
  rw [hstat, list_re] at hsum_le
  set L := (vlaw (O h) weight P start).map fun l => (F l.1.1 l.2 (pd l.1.2)).re
  have hnn : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hx
    simp only [F]; split_ifs
    · simp only [Matrix.traceAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.trace,
        Matrix.diag, pd_diag]
      rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun i _ => by rw [Complex.ofReal_re]; positivity)
    · simp
  have hmem : ((l.1.1, sl l.1.2 h), l.2) ∈ vlaw (O h) weight P start := by
    have hp := jlaw_proj O weight P (Phi0 start) h
    have hs : sl (Phi0 (α := α) start) h = start := rfl
    rw [hs] at hp
    rw [← hp]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  have hterm := List.single_le_sum hnn _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  simp only [F, if_pos hlq, Matrix.traceAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.trace, Matrix.diag, pd_diag, Complex.re_sum, Complex.ofReal_re] at hterm
  have hsum0 : ∑ i, ‖sl l.1.2 h i‖ ^ 2 = 0 :=
    le_antisymm (hterm.trans hsum_le) (Finset.sum_nonneg (fun i _ => by positivity))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hsum0 i (Finset.mem_univ _)
  simpa [sl] using this

end T10

end
end


-- ===== T10/Out2 =====
section

/-! # Theorem 10, part Out2: the correlation upper bound -/

open Matrix QAlgorithms QAlgorithms.RetainedOracle L12
open scoped ComplexConjugate

noncomputable section

namespace T10

variable {R D : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem tbound (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s) (m : I → ℝ) (hm : ∀ i, |m i| ≤ 1)
    (Φ : EuclideanSpace ℂ (Hs R D × I)) :
    |∑ h, chiR h * ∑ i, m i * ‖Φ (h, i)‖ ^ 2| ≤ (2 / s) ^ R * ‖hAct (Bm R D s) Φ‖ ^ 2 := by
  have hs0 : 0 < s := by linarith
  set Ψ := hAct (Bm R D s) Φ
  have hΦ : Φ = hAct (Bi R D s) Ψ := by rw [← hAct_mul, Bi_Bm hD s hs0, hAct_one]
  set col : I → EuclideanSpace ℂ (Hs R D) := fun i => WithLp.toLp 2 fun h => Ψ (h, i)
  have hcol : ∀ h i, Φ (h, i) = (mv (Bi R D s) (col i)) h := by
    intro h i; rw [hΦ]; simp [hAct, mv, col, Matrix.mulVec, dotProduct]
  have e : ∑ h, chiR h * ∑ i, m i * ‖Φ (h, i)‖ ^ 2 =
      ∑ i, m i * ∑ h, chiR h * ‖(mv (Bi R D s) (col i)) h‖ ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun h _ => ?_))
    rw [hcol]; ring
  have hnorm : ‖Ψ‖ ^ 2 = ∑ i, ‖col i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [EuclideanSpace.norm_sq_eq]
  rw [e, hnorm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  have hb := col_bias (R := R) hD heven s hs (col i)
  calc |m i| * |∑ h, chiR h * ‖(mv (Bi R D s) (col i)) h‖ ^ 2|
      ≤ 1 * ((2 / s) ^ R * ‖col i‖ ^ 2) :=
        mul_le_mul (hm i) hb (abs_nonneg _) zero_le_one
    _ = (2 / s) ^ R * ‖col i‖ ^ 2 := one_mul _

theorem start_norm (hD : 0 < D) (s : ℝ) (start : I → ℂ) :
    ‖hAct (Bm R D s) (Phi0 (α := Hs R D) start)‖ ^ 2 = (D : ℝ) ^ R * ∑ i, ‖start i‖ ^ 2 := by
  have e : hAct (Bm R D s) (Phi0 (α := Hs R D) start) = Phi0 start := by
    ext ⟨h, i⟩
    simp only [hAct, Phi0, PiLp.toLp_apply, ← Finset.sum_mul]
    rw [Bm, ptens_rowsum]; simp [gM_rowsum hD]
  rw [e, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Phi0, PiLp.toLp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
  push_cast; ring

theorem fsum_swap {β α : Type*} [Fintype α] (L : List β) (c : α → ℝ) (f : β → α → ℝ) :
    ∑ h, c h * (L.map fun l => f l h).sum = (L.map fun l => ∑ h, c h * f l h).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [mul_add, Finset.sum_add_distrib, ih]

variable {r : ℕ} {J : Fin r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {ctl : Fin r → Bool}

theorem corr_upper (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s) (lam : ℝ)
    (hlam : 1 + 4 * (s - 1) / Real.sqrt D ≤ lam)
    (O : Hs R D → (k : Fin r) → Matrix (J k) (J k) ℂ) (weight : Fin r → ℕ)
    (hO : ∀ k, OneBit (weight k = 0) (fun h => O h k)) (P : QueryProgram J ctl I)
    (start : I → ℂ) (q : ℕ) (hq : ∀ h, worstCaseQueries P (O h) weight (pd start) ≤ q)
    (m : I → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    ∑ h, chiR h * (diagHom m (fsum (O h) P (pd start))).re ≤
      (2 / s) ^ R * lam ^ (2 * q) * ((D : ℝ) ^ R * ∑ i, ‖start i‖ ^ 2) := by
  have hl1 : 1 ≤ lam := by
    have : 0 ≤ 4 * (s - 1) / Real.sqrt D := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    linarith
  have hl0 : 0 < lam := by linarith
  simp only [fsum_stat O weight P start m, Complex.ofReal_re]
  rw [fsum_swap]
  set L := jlaw O weight P (Phi0 (α := Hs R D) start)
  have hpot := jlaw_pot O weight (Bm R D s) lam hl1
    (fun step Φ => step_hyp hD s hs lam hlam O weight hO step Φ) P (Phi0 start)
  rw [hA_eq, start_norm hD] at hpot
  have hterm : ∀ l ∈ L, (∑ h, chiR h * (if l.1.1 = true then ∑ i, m i * ‖l.1.2 (h, i)‖ ^ 2 else 0)) ≤
      (2 / s) ^ R * lam ^ (2 * q) * (((lam ^ l.2)⁻¹) ^ 2 * ‖hA (Bm R D s) l.1.2‖ ^ 2) := by
    intro l hl
    have hc : 0 ≤ (2 / s) ^ R := by positivity
    by_cases hlq : q < l.2
    · have h0 := leaf_zero O weight P start q hq l hl hlq
      rw [h0]
      have : (∑ h, chiR h * (if l.1.1 = true then ∑ i, m i * ‖(0 : EuclideanSpace ℂ (Hs R D × I)) (h, i)‖ ^ 2
          else 0)) = 0 := by
        split_ifs <;> simp
      rw [this]; positivity
    · push Not at hlq
      have hle : ∑ h, chiR h * (if l.1.1 = true then ∑ i, m i * ‖l.1.2 (h, i)‖ ^ 2 else 0) ≤
          (2 / s) ^ R * ‖hAct (Bm R D s) l.1.2‖ ^ 2 := by
        split_ifs
        · exact (le_abs_self _).trans (tbound hD heven s hs m hm _)
        · simp only [mul_zero, Finset.sum_const_zero]; positivity
      refine hle.trans ?_
      rw [hA_eq]
      have hfac : 1 ≤ lam ^ (2 * q) * ((lam ^ l.2)⁻¹) ^ 2 := by
        rw [inv_pow, ← pow_mul, show 2 * q = 2 * (q - l.2) + l.2 * 2 by omega, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hl0.ne'), mul_one]
        exact one_le_pow₀ hl1
      calc (2 / s) ^ R * ‖hAct (Bm R D s) l.1.2‖ ^ 2
          = (2 / s) ^ R * (1 * ‖hAct (Bm R D s) l.1.2‖ ^ 2) := by ring
        _ ≤ (2 / s) ^ R * ((lam ^ (2 * q) * ((lam ^ l.2)⁻¹) ^ 2) * ‖hAct (Bm R D s) l.1.2‖ ^ 2) := by
          gcongr
        _ = _ := by ring
  calc (L.map fun l => ∑ h, chiR h * (if l.1.1 = true then ∑ i, m i * ‖l.1.2 (h, i)‖ ^ 2 else 0)).sum
      ≤ (L.map fun l => (2 / s) ^ R * lam ^ (2 * q) * (((lam ^ l.2)⁻¹) ^ 2 * ‖hA (Bm R D s) l.1.2‖ ^ 2)).sum :=
        List.sum_le_sum (fun l hl => hterm l hl)
    _ = (2 / s) ^ R * lam ^ (2 * q) * (L.map fun l => ((lam ^ l.2)⁻¹) ^ 2 * ‖hA (Bm R D s) l.1.2‖ ^ 2).sum := by
        rw [List.sum_map_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpot (by positivity)

end T10

end
end


-- ===== T10/Main =====
section

/-! # Theorem 10, part Main: every universal solver's budget is large -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper L12 QAlgorithms.RetainedOracle

noncomputable section

namespace T10

variable {R D : ℕ}

theorem chiR_pm (h : Hs R D) : chiR h = 1 ∨ chiR h = -1 := by
  rw [← frd_signR h]; split_ifs <;> simp

theorem diag_retained {N work I : ℕ} (layout : Fin I ≃ Fin N × Fin work) (X : Matrix (Fin I) (Fin I) ℂ)
    (m : Fin N → ℝ) :
    ∑ x, m x * ((traceRight (X.submatrix layout.symm layout.symm)) x x).re =
      (diagHom (fun i => m (layout i).1) X).re := by
  simp only [traceRight, Matrix.of_apply, Matrix.submatrix_apply, diagHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Complex.re_sum, Complex.re_ofReal_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun x w => m x * (X (layout.symm (x, w)) (layout.symm (x, w))).re)]
  exact Fintype.sum_equiv layout.symm _ _ (fun p => by simp)

theorem budget_bound (hR : 0 < R) (hD : 2 ≤ D) (heven : Even D) (kappa : ℝ) (hk : 2 < kappa)
    (d : ℕ) (b : ℕ) (decode : Qubits b → ℂ)
    (O : Hs R D → (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters (NN R D) b 0 k)
        (OptimalQLSP.OracleRegisters (NN R D) b 0 k) ℂ)
    (hacc : ∀ h, LinearSystemAccess.IsTwoSidedSparseAccess
        (AN R D hR (by omega) kappa (yIn h)) d decode (O h 0) (O h 2) (O h 1) (O h 3))
    (hprep : ∀ h, LinearSystemAccess.IsWorkspaceStatePrep (bN R D hR (by omega)) (O h 4))
    (hob : ∀ k, OneBit (wt1 k = 0) (fun h => O h k)) (hd1 : D + 1 ≤ d)
    (eps : ℝ) {I work : ℕ} (layout : Fin I ≃ Fin (NN R D) × Fin work)
    (start : EuclideanSpace ℂ (Fin I)) (hst : IsState start)
    (P : QueryProgram (OptimalQLSP.OracleRegisters (NN R D) b 0) (fun _ => true) (Fin I)) (budget : ℕ)
    (hsolver : OptimalQLSP.IsUniversalSolver (NN_pos R D hR (by omega)) d kappa eps decode layout start hst
      P budget)
    (hpe : 2 * eps ≤ (1 - 2 / kappa) ^ (12 * R) / 3) :
    ((1 - 2 / kappa) ^ (12 * R) / 3 - 2 * eps) / 2 ≤
      (2 / 16) ^ R * (1 + 4 * (16 - 1) / Real.sqrt D) ^ (2 * budget) := by
  have hD0 : 0 < D := by omega
  obtain ⟨-, -, -, -, -, hall⟩ := hsolver
  set pm := (1 - 2 / kappa) ^ (12 * R) / 3
  set m : Fin (NN R D) → ℝ := fun x => sc ((eN R D hR hD0).symm x)
  have hm : ∀ x, |m x| ≤ 1 := fun x => sc_abs _
  have hbN : bN R D hR hD0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℂ _ => v ⟨0, NN_pos R D hR hD0⟩) h0
    simp [bN] at this
  have per : ∀ h, (pm - 2 * eps) / 2 ≤ chiR h *
      (diagHom (fun i => m (layout i).1) (fsum (O h) P (pd (WithLp.ofLp start)))).re ∧
      worstCaseQueries P (O h) wt1 (pd (WithLp.ofLp start)) ≤ budget := by
    intro h
    obtain ⟨hU, hn1, hn2⟩ := inst_norms hR hD kappa hk h
    obtain ⟨hsol, hwc⟩ := hall (AN R D hR hD0 kappa (yIn h)) hU (inst_sparse hR hD heven kappa d hd1 h)
      hn1 hn2 (bN R D hR hD0) hbN (O h) (hacc h) (hprep h)
    refine ⟨?_, hwc⟩
    have hl := lower_inst _ _ hU _ hbN _ _ eps hsol m hm (chiR h) (chiR_pm h) pm
      (inst_corr hR hD heven kappa hk h hU hbN) hpe
    have e := diag_retained layout (fsum (O h) P (pd (WithLp.ofLp start))) m
    unfold retainedOutput at hl
    exact hl.trans (le_of_eq (by rw [← e]; rfl))
  have hup := corr_upper hD0 heven 16 (by norm_num) (1 + 4 * (16 - 1) / Real.sqrt D) le_rfl O wt1 hob P
    (WithLp.ofLp start) budget (fun h => (per h).2) (fun i => m (layout i).1) (fun i => hm _)
  have hs1 : ∑ i, ‖(WithLp.ofLp start) i‖ ^ 2 = 1 := by
    have := hst; unfold IsState at this
    rw [← EuclideanSpace.norm_sq_eq, this, one_pow]
  rw [hs1, mul_one] at hup
  have hlow : (D : ℝ) ^ R * ((pm - 2 * eps) / 2) ≤
      ∑ h, chiR h * (diagHom (fun i => m (layout i).1) (fsum (O h) P (pd (WithLp.ofLp start)))).re := by
    have : ∑ _h : Hs R D, (pm - 2 * eps) / 2 = (D : ℝ) ^ R * ((pm - 2 * eps) / 2) := by
      simp [Finset.card_univ, Fintype.card_pi]
    rw [← this]
    exact Finset.sum_le_sum (fun h _ => (per h).1)
  have hDR : 0 < (D : ℝ) ^ R := by positivity
  have := hlow.trans hup
  rw [show (2 / 16 : ℝ) ^ R * (1 + 4 * (16 - 1) / Real.sqrt D) ^ (2 * budget) * (D : ℝ) ^ R =
    (D : ℝ) ^ R * ((2 / 16 : ℝ) ^ R * (1 + 4 * (16 - 1) / Real.sqrt D) ^ (2 * budget)) by ring] at this
  exact le_of_mul_le_mul_left this hDR

end T10

end
end


-- ===== T10/Arith =====
section

/-! # Theorem 10, part Arith: parameter arithmetic -/

noncomputable section

namespace T10

theorem floor_facts (x : ℝ) (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ ∧ (⌊x⌋₊ : ℝ) ≤ x ∧ x / 2 ≤ ⌊x⌋₊ := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  refine ⟨h1, Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one x
  have h1' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  linarith

/-- The arithmetic core: from the per-budget inequality to the lower bound. -/
theorem arith (kappa eps : ℝ) (hk : 48 ≤ kappa) (he0 : 0 < eps) (he : eps ≤ Real.exp (-8))
    (d D q : ℕ) (hd : 3 ≤ d) (hD : d ≤ D + 2) (hD2 : 2 ≤ D)
    (hmain : ∀ R : ℕ, R = ⌊kappa / 48⌋₊ * ⌊Real.log (1 / eps) / 2⌋₊ →
      2 * eps ≤ (1 - 2 / kappa) ^ (12 * R) / 3 →
      ((1 - 2 / kappa) ^ (12 * R) / 3 - 2 * eps) / 2 ≤
        (2 / 16) ^ R * (1 + 4 * (16 - 1) / Real.sqrt D) ^ (2 * q)) :
    1 / 184320 * kappa * Real.sqrt d * Real.log (1 / eps) ≤ q := by
  set L := Real.log (1 / eps) with hL
  have hL8 : 8 ≤ L := by
    rw [hL, one_div, Real.log_inv]
    have := Real.log_le_log he0 he
    rw [Real.log_exp] at this; linarith
  obtain ⟨hk1, hk2, hk3⟩ := floor_facts (kappa / 48) (by rw [le_div_iff₀ (by norm_num)]; linarith)
  obtain ⟨hm1, hm2, hm3⟩ := floor_facts (L / 2) (by linarith)
  set k := ⌊kappa / 48⌋₊
  set m := ⌊L / 2⌋₊
  set R := k * m
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ m := by
      have := Nat.lt_floor_add_one (L / 2)
      have h' : (3 : ℝ) < m := by linarith
      have : (3 : ℕ) < m := by exact_mod_cast h'
      exact_mod_cast this
    exact_mod_cast this
  have hRm : m ≤ R := Nat.le_mul_of_pos_left m hk1
  have hR4 : 4 ≤ R := hm4.trans hRm
  have hkap : 0 < kappa := by linarith
  -- α^(12k) ≥ 1/2
  set α := 1 - 2 / kappa
  have hα0 : 0 ≤ α := by
    have : 2 / kappa ≤ 1 := by rw [div_le_one hkap]; linarith
    linarith
  have hαk : (1 / 2 : ℝ) ≤ α ^ (12 * k) := by
    have hb := one_add_mul_le_pow (a := -(2 / kappa)) (by
      have : 2 / kappa ≤ 2 := by rw [div_le_iff₀ hkap]; linarith
      linarith) (12 * k)
    have : (12 * k : ℕ) * (2 / kappa) ≤ 1 / 2 := by
      push_cast
      rw [show (12 : ℝ) * k * (2 / kappa) = 24 * k / kappa by ring, div_le_iff₀ hkap]
      linarith
    have e : α = 1 + -(2 / kappa) := by simp only [α]; ring
    rw [e]; linarith
  have hpm : (1 / 2 : ℝ) ^ m / 3 ≤ α ^ (12 * R) / 3 := by
    rw [show 12 * R = 12 * k * m by simp only [R]; ring, pow_mul]
    gcongr
  -- eps ≤ (1/4)^m
  have hexp2 : Real.exp (-2) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have heps : eps ≤ (1 / 4 : ℝ) ^ m := by
    have h1 : eps = Real.exp (-L) := by
      rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log he0]
    rw [h1]
    calc Real.exp (-L) ≤ Real.exp (-2 * m) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-2) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 4) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp2 m
  have hhalf : (1 / 2 : ℝ) ^ m ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4
      _ = 1 / 16 := by norm_num
  have hq4 : (1 / 4 : ℝ) ^ m = ((1 / 2) ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hP : 0 < (1 / 2 : ℝ) ^ m := by positivity
  have h2e : 2 * eps ≤ (1 / 2 : ℝ) ^ m / 8 := by
    rw [hq4] at heps; nlinarith
  have hpe : 2 * eps ≤ α ^ (12 * R) / 3 := by linarith
  have key := hmain R rfl hpe
  set lam := 1 + 4 * (16 - 1) / Real.sqrt D
  have hX : (1 / 2 : ℝ) ^ m / 12 ≤ (2 / 16) ^ R * lam ^ (2 * q) := by
    refine le_trans ?_ key; linarith
  -- 2^R ≤ lam^(2q)
  have h8 : (8 : ℝ) ^ R * (2 / 16) ^ R = 1 := by rw [← mul_pow]; norm_num
  have hX2 : (8 : ℝ) ^ R * ((1 / 2) ^ m / 12) ≤ lam ^ (2 * q) := by
    have := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 8 ^ R)
    rwa [← mul_assoc, h8, one_mul] at this
  have h4R : (4 : ℝ) ^ R ≤ (8 : ℝ) ^ R * (1 / 2) ^ m := by
    have : (1 / 2 : ℝ) ^ R ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hRm
    calc (4 : ℝ) ^ R = 8 ^ R * (1 / 2) ^ R := by rw [← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  have h2R : (12 : ℝ) ≤ 2 ^ R := by
    calc (12 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hR4
  have hfin : (2 : ℝ) ^ R ≤ lam ^ (2 * q) := by
    have e4 : (4 : ℝ) ^ R = 2 ^ R * 2 ^ R := by rw [← mul_pow]; norm_num
    have : (2 : ℝ) ^ R ≤ 4 ^ R / 12 := by
      rw [e4, le_div_iff₀ (by norm_num)]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) R]
    calc (2 : ℝ) ^ R ≤ 4 ^ R / 12 := this
      _ ≤ (8 ^ R * (1 / 2) ^ m) / 12 := by gcongr
      _ = 8 ^ R * ((1 / 2) ^ m / 12) := by ring
      _ ≤ _ := hX2
  -- logs
  have hDpos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < D))
  have hlam0 : 0 < lam := by positivity
  have hlog : (R : ℝ) * Real.log 2 ≤ 2 * q * (60 / Real.sqrt D) := by
    have h1 := Real.log_le_log (by positivity) hfin
    rw [Real.log_pow, Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos hlam0
    have h3 : lam - 1 = 60 / Real.sqrt D := by simp only [lam]; ring
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hq : (R : ℝ) * Real.log 2 * Real.sqrt D / 120 ≤ q := by
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right hlog hDpos.le
    rw [show 2 * (q : ℝ) * (60 / Real.sqrt D) * Real.sqrt D = 120 * q by field_simp; ring] at this
    linarith
  -- lower bounds on R, √D, log 2
  have hRlow : kappa * L / 384 ≤ (R : ℝ) := by
    simp only [R]; push_cast
    have : kappa / 96 * (L / 4) ≤ (k : ℝ) * m :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    linarith
  have hsd : Real.sqrt d / 2 ≤ Real.sqrt D := by
    have : (d : ℝ) / 4 ≤ D := by
      have : (d : ℝ) ≤ D + 2 := by exact_mod_cast hD
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc Real.sqrt d / 2 = Real.sqrt (d / 4) := by
          rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt this
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLpos : 0 ≤ L := by linarith
  calc 1 / 184320 * kappa * Real.sqrt d * L
      = (kappa * L / 384) * (1 / 2) * (Real.sqrt d / 2) / 120 := by ring
    _ ≤ (R : ℝ) * Real.log 2 * Real.sqrt D / 120 := by
        gcongr
    _ ≤ q := hq

end T10

end
end


-- ===== Final =====

open scoped Matrix ComplexConjugate ENNReal ComplexOrder
open QAlgorithms in
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∃ kappa0 : ℝ, 1 ≤ kappa0 ∧
      ∃ d0 : ℕ, 1 ≤ d0 ∧
      ∃ eps0 : ℝ, 0 < eps0 ∧ eps0 < 1 ∧
      ∀ kappa : ℝ, ∀ hkappa : 1 ≤ kappa, kappa0 ≤ kappa →
      ∀ d : ℕ, ∀ hd : 1 ≤ d, d0 ≤ d →
      ∀ eps : ℝ, ∀ heps : 0 < eps ∧ eps < 1, eps ≤ eps0 →
        ENNReal.ofReal (c * kappa * Real.sqrt (d : ℝ) * Real.log (1 / eps)) ≤
          OptimalQLSP.queryComplexity d hd kappa eps hkappa heps := by
  refine ⟨1 / 184320, by norm_num, 48, by norm_num, 3, by norm_num, Real.exp (-8), Real.exp_pos _,
    by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num), ?_⟩
  intro kappa hkappa hk0 d hd hd0 eps heps he0
  have hL8 : 8 ≤ Real.log (1 / eps) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log heps.1 he0
    rw [Real.log_exp] at this; linarith
  obtain ⟨hk1, -, -⟩ := T10.floor_facts (kappa / 48) (by rw [le_div_iff₀ (by norm_num)]; linarith)
  obtain ⟨hm1, -, -⟩ := T10.floor_facts (Real.log (1 / eps) / 2) (by linarith)
  obtain ⟨R, hRdef⟩ : ∃ R, R = ⌊kappa / 48⌋₊ * ⌊Real.log (1 / eps) / 2⌋₊ := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; exact Nat.mul_pos hk1 hm1
  set D := 2 * ((d - 1) / 2) with hDdef
  have hD2 : 2 ≤ D := by omega
  have heven : Even D := ⟨(d - 1) / 2, by omega⟩
  have hd1 : D + 1 ≤ d := by omega
  have hdD : d ≤ D + 2 := by omega
  have hdN : d ≤ T10.NN R D := by
    simp only [T10.NN, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith
  obtain ⟨b, decode, O, hacc, hprep, hob⟩ := T10.oracles_exist R D hR hD2 heven kappa d hd1 hdN
  unfold OptimalQLSP.queryComplexity
  refine le_iSup_of_le (T10.NN R D) (le_iSup_of_le (T10.NN_pos R D hR (by omega)) (le_iSup_of_le hdN
    (le_iSup_of_le b (le_iSup_of_le 0 (le_iSup_of_le decode ?_)))))
  refine le_sInf ?_
  rintro q ⟨budget, rfl, I, work, layout, start, hst, P, hsolver⟩
  apply ENNReal.ofReal_le_of_le_toReal
  rw [ENNReal.toReal_natCast]
  refine T10.arith kappa eps (by linarith) heps.1 he0 d D budget (by omega) hdD hD2 ?_
  intro R' hR' hpe
  rw [← hRdef] at hR'
  subst hR'
  exact T10.budget_bound hR hD2 heven kappa (by linarith) d b decode O hacc hprep hob hd1 eps layout
    start hst P budget hsolver hpe



