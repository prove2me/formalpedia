-- Prove2me | solution 1 for QROMSuccinctQMA.claim_5_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:10:20.063037+00:00
-- url     : https://prove2.me/submissions/383c36e8-e8ba-4fa5-a302-307da2d6bd20

import Mathlib
import Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix
open QROMSuccinctQMA

section gen
variable {G : Type} [Fintype G] [DecidableEq G]

lemma opNorm_mul_le' (A B : Matrix G G ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_neg' (A : Matrix G G ℂ) : opNorm (-A) = opNorm A := by
  unfold opNorm; rw [map_neg, norm_neg]

lemma opNorm_nonneg' (A : Matrix G G ℂ) : 0 ≤ opNorm A := norm_nonneg _

lemma opNorm_proj_le_one (P : Matrix G G ℂ) (h1 : P * P = P) (h2 : Pᴴ = P) : opNorm P ≤ 1 := by
  unfold opNorm
  set p := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) P with hpdef
  have hs : star p = p := by
    rw [hpdef, ← map_star]; congr 1
  have hp : p * p = p := by rw [hpdef, ← map_mul, h1]
  have := CStarRing.norm_star_mul_self (x := p)
  rw [hs, hp] at this
  nlinarith [norm_nonneg p]

lemma opNorm_le_of (A : Matrix G G ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : G → ℂ, ∑ g, ‖(A *ᵥ v) g‖ ^ 2 ≤ c ^ 2 * ∑ g, ‖v g‖ ^ 2) : opNorm A ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 := h (WithLp.ofLp v)
  have h2 : ∀ g, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) A v) g = (A *ᵥ (WithLp.ofLp v)) g := by
    intro g; rfl
  simp only [h2]
  calc Real.sqrt (∑ g, ‖(A *ᵥ (WithLp.ofLp v)) g‖ ^ 2) ≤ Real.sqrt (c ^ 2 * ∑ g, ‖v g‖ ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = c * Real.sqrt (∑ g, ‖v g‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
end gen

section site
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

lemma sum_site (x : X) (D : DB X m) (F : DB X m → ℂ) :
    ∑ D' : DB X m, (if ∀ z, z ≠ x → D z = D' z then F D' else 0)
      = ∑ c : Cell m, F (Function.update D x c) := by
  have h1 : ∀ D' : DB X m, (if ∀ z, z ≠ x → D z = D' z then F D' else 0)
      = ∑ c : Cell m, if D' = Function.update D x c then F (Function.update D x c) else 0 := by
    intro D'
    by_cases h : ∀ z, z ≠ x → D z = D' z
    · rw [if_pos h]
      have hD : D' = Function.update D x (D' x) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update_of_ne hz, h z hz]
      rw [Finset.sum_eq_single (D' x)]
      · rw [if_pos hD, ← hD]
      · intro c _ hc
        rw [if_neg]
        intro h2
        apply hc
        have := congrFun h2 x
        simp at this
        exact this.symm
      · intro h2; exact absurd (Finset.mem_univ _) h2
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro h2
      apply h
      intro z hz
      rw [h2, Function.update_of_ne hz]
  simp only [h1]
  rw [Finset.sum_comm]
  simp

lemma siteOp_mulVec (x : X) (A : Matrix (Cell m) (Cell m) ℂ) (w : DB X m → ℂ) (D : DB X m) :
    (siteOp x A *ᵥ w) D = ∑ c : Cell m, A (D x) c * w (Function.update D x c) := by
  simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_site x D (fun D' => A (D x) (D' x) * w D')]
  simp

lemma siteOp_mul (x : X) (A B : Matrix (Cell m) (Cell m) ℂ) :
    (siteOp x A * siteOp x B : Matrix (DB X m) (DB X m) ℂ) = siteOp x (A * B) := by
  ext D D''
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_site x D (fun D' => A (D x) (D' x) * (if ∀ z, z ≠ x → D' z = D'' z then B (D' x) (D'' x) else 0))]
  have hiff : ∀ c : Cell m, (∀ z, z ≠ x → Function.update D x c z = D'' z) ↔ (∀ z, z ≠ x → D z = D'' z) := by
    intro c
    constructor
    · intro h z hz; rw [← h z hz, Function.update_of_ne hz]
    · intro h z hz; rw [Function.update_of_ne hz, h z hz]
  simp only [hiff, Function.update_self]
  by_cases h : ∀ z, z ≠ x → D z = D'' z
  · simp [h]
  · simp [h]

lemma siteOp_zero (x : X) : (siteOp x (0 : Matrix (Cell m) (Cell m) ℂ) : Matrix (DB X m) (DB X m) ℂ) = 0 := by
  ext D D'; simp [siteOp]

lemma siteOp_conjTranspose (x : X) (A : Matrix (Cell m) (Cell m) ℂ) :
    (siteOp x A : Matrix (DB X m) (DB X m) ℂ)ᴴ = siteOp x Aᴴ := by
  ext D D'
  simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
  have : (∀ z, z ≠ x → D' z = D z) ↔ (∀ z, z ≠ x → D z = D' z) :=
    ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos (this.mpr h), if_pos h]
  · have h' : ¬ ∀ z, z ≠ x → D' z = D z := fun h2 => h (this.mp h2)
    rw [if_neg h', if_neg h]; simp

lemma siteOp_diag_comm (x : X) (A : Matrix (Cell m) (Cell m) ℂ) (d : DB X m → ℂ)
    (hd : ∀ D D' : DB X m, (∀ z, z ≠ x → D z = D' z) → d D = d D') :
    siteOp x A * Matrix.diagonal d = Matrix.diagonal d * siteOp x A := by
  ext D D'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [siteOp, Matrix.of_apply]
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos h, hd D D' h]; ring
  · rw [if_neg h]; ring

lemma hatAmp_zero (a : Bits m) : hatAmp m a (zeros m) = (((Real.sqrt 2)⁻¹ ^ m : ℝ) : ℂ) := by
  simp [hatAmp, bdot, zeros]

lemma hz_entry (a b : Bits m) : hatZeroProj m (some a) (some b) = (((2 : ℝ) ^ m)⁻¹ : ℝ) := by
  simp only [hatZeroProj, Matrix.of_apply, hatAmp_zero]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]

lemma hz_herm : (hatZeroProj m)ᴴ = hatZeroProj m := by
  ext a b
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Matrix.conjTranspose_apply, hatZeroProj, hatAmp_zero]

lemma hz_idem : hatZeroProj m * hatZeroProj m = hatZeroProj m := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · simp only [hz_entry]
    have : hatZeroProj m (some a) none = 0 := by simp [hatZeroProj]
    rw [this, zero_mul, zero_add, Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]
    rw [hc]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
end site

section main
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

/-- `D` has a collision involving the cell `x`. -/
def cxP (x : X) (D : DB X m) : Prop := ∃ z, z ≠ x ∧ D z = D x ∧ D x ≠ none

/-- no collision among the cells other than `x`. -/
def ncP (x : X) (D : DB X m) : Prop :=
  ∀ z z', z ≠ x → z' ≠ x → z ≠ z' → D z ≠ none → D z' ≠ none → D z ≠ D z'

open Classical in
lemma count_bound (x : X) (t : ℕ) (g : DB X m → ℝ) (hg : ∀ D, 0 ≤ g D)
    (hgt : ∀ D, g D ≠ 0 → dbSize D ≤ t) :
    ∑ p : DB X m × Bits m, (if cxP x p.1 then g (Function.update p.1 x (some p.2)) else 0)
      ≤ t * ∑ D, g D := by
  let T : DB X m × Bits m → DB X m × X → ℝ := fun p q =>
    if q.2 ≠ x ∧ q.1 q.2 ≠ none ∧ p.1 = Function.update q.1 x (q.1 q.2) ∧ q.1 x = some p.2
      then g q.1 else 0
  have hT : ∀ p q, 0 ≤ T p q := by
    intro p q; simp only [T]; split_ifs
    · exact hg _
    · exact le_refl _
  have h1 : ∀ p : DB X m × Bits m,
      (if cxP x p.1 then g (Function.update p.1 x (some p.2)) else 0) ≤ ∑ q, T p q := by
    intro p
    by_cases hc : cxP x p.1
    · rw [if_pos hc]
      obtain ⟨z, hz, hzx, hne⟩ := hc
      have : T p (Function.update p.1 x (some p.2), z) = g (Function.update p.1 x (some p.2)) := by
        simp only [T]
        rw [if_pos]
        refine ⟨hz, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hz, hzx]; exact hne
        · rw [Function.update_of_ne hz, hzx]; simp
        · simp
      rw [← this]
      exact Finset.single_le_sum (fun q _ => hT p q) (Finset.mem_univ _)
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun q _ => hT p q
  calc ∑ p : DB X m × Bits m, (if cxP x p.1 then g (Function.update p.1 x (some p.2)) else 0)
      ≤ ∑ p : DB X m × Bits m, ∑ q, T p q := Finset.sum_le_sum fun p _ => h1 p
    _ = ∑ q : DB X m × X, ∑ p : DB X m × Bits m, T p q := Finset.sum_comm
    _ ≤ ∑ q : DB X m × X, (if q.1 q.2 ≠ none then g q.1 else 0) := by
        apply Finset.sum_le_sum
        intro q _
        rw [Fintype.sum_prod_type_right]
        have h2 : ∀ b : Bits m, ∑ D : DB X m, T (D, b) q
            = if q.2 ≠ x ∧ q.1 q.2 ≠ none ∧ q.1 x = some b then g q.1 else 0 := by
          intro b
          simp only [T]
          by_cases hA : q.2 ≠ x ∧ q.1 q.2 ≠ none ∧ q.1 x = some b
          · rw [if_pos hA]
            rw [Finset.sum_eq_single (Function.update q.1 x (q.1 q.2))]
            · rw [if_pos ⟨hA.1, hA.2.1, rfl, hA.2.2⟩]
            · intro D _ hD
              rw [if_neg]; intro h; exact hD h.2.2.1
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hA]
            apply Finset.sum_eq_zero
            intro D _
            rw [if_neg]; intro h; exact hA ⟨h.1, h.2.1, h.2.2.2⟩
        simp only [h2]
        by_cases hq : q.1 q.2 ≠ none
        · rw [if_pos hq]
          rcases hx : q.1 x with _ | b0
          · simp; exact hg _
          · rw [Finset.sum_eq_single b0]
            · split_ifs
              · exact le_refl _
              · exact hg _
            · intro b _ hb
              rw [if_neg]; intro h; apply hb; exact (Option.some.inj h.2.2).symm
            · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hq]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro b _
          rw [if_neg]; intro h; exact hq h.2.1
    _ = ∑ D : DB X m, (dbSize D : ℝ) * g D := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro D _
        rw [← Finset.sum_filter]
        show ∑ a ∈ Finset.univ.filter (fun a => D a ≠ none), g D = _
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold dbSize
        congr
    _ ≤ ∑ D : DB X m, (t : ℝ) * g D := by
        apply Finset.sum_le_sum
        intro D _
        by_cases h0 : g D = 0
        · rw [h0]; simp
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt D h0) (hg D)
    _ = t * ∑ D, g D := by rw [Finset.mul_sum]

open Classical in
lemma key_norm (x : X) (t : ℕ) :
    opNorm (dbDiag (cxP (m := m) x) * siteOp x (hatZeroProj m) * PiSize X m t) ≤ Real.sqrt (t / 2 ^ m) := by
  apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
  intro v
  rw [Real.sq_sqrt (by positivity)]
  set w : DB X m → ℂ := PiSize X m t *ᵥ v with hw
  have hwD : ∀ D, w D = (if dbSize D ≤ t then 1 else 0) * v D := by
    intro D; rw [hw, PiSize, dbDiag, Matrix.mulVec_diagonal]
  have hu : ∀ D, ((dbDiag (cxP (m := m) x) * siteOp x (hatZeroProj m) * PiSize X m t) *ᵥ v) D
      = (if cxP x D then 1 else 0) * ∑ c : Cell m, hatZeroProj m (D x) c * w (Function.update D x c) := by
    intro D
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dbDiag, Matrix.mulVec_diagonal, siteOp_mulVec]
  have hpt : ∀ D, ‖((dbDiag (cxP (m := m) x) * siteOp x (hatZeroProj m) * PiSize X m t) *ᵥ v) D‖ ^ 2
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ b : Bits m, (if cxP x D then ‖w (Function.update D x (some b))‖ ^ 2 else 0) := by
    intro D
    rw [hu]
    by_cases hc : cxP x D
    · simp only [if_pos hc, one_mul]
      obtain ⟨z, hz, hzx, hne⟩ := hc
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
      rw [ha, Fintype.sum_option]
      have h0 : hatZeroProj m (some a) none = 0 := by simp [hatZeroProj]
      rw [h0, zero_mul, zero_add]
      simp only [hz_entry]
      rw [← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcs : ‖∑ b : Bits m, w (Function.update D x (some b))‖ ^ 2
          ≤ (2 : ℝ) ^ m * ∑ b : Bits m, ‖w (Function.update D x (some b))‖ ^ 2 := by
        calc ‖∑ b : Bits m, w (Function.update D x (some b))‖ ^ 2
            ≤ (∑ b : Bits m, ‖w (Function.update D x (some b))‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (Finset.univ : Finset (Bits m)).card * ∑ b : Bits m, ‖w (Function.update D x (some b))‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ = _ := by
              congr 1
              simp [Bits]
      have hpos : (0 : ℝ) < 2 ^ m := by positivity
      calc (((2 : ℝ) ^ m)⁻¹) ^ 2 * ‖∑ b : Bits m, w (Function.update D x (some b))‖ ^ 2
          ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * ((2 : ℝ) ^ m * ∑ b : Bits m, ‖w (Function.update D x (some b))‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by field_simp
    · simp [hc]
  have hg : ∀ D, ‖w D‖ ^ 2 ≤ ‖v D‖ ^ 2 ∧ (‖w D‖ ^ 2 ≠ 0 → dbSize D ≤ t) := by
    intro D
    rw [hwD]
    by_cases h : dbSize D ≤ t
    · simp [h]
    · simp [h]
  calc ∑ D, ‖((dbDiag (cxP (m := m) x) * siteOp x (hatZeroProj m) * PiSize X m t) *ᵥ v) D‖ ^ 2
      ≤ ∑ D : DB X m, ((2 : ℝ) ^ m)⁻¹ * ∑ b : Bits m, (if cxP x D then ‖w (Function.update D x (some b))‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun D _ => hpt D
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ p : DB X m × Bits m, (if cxP x p.1 then ‖w (Function.update p.1 x (some p.2))‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * (t * ∑ D, ‖w D‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (count_bound x t (fun D => ‖w D‖ ^ 2) (fun D => sq_nonneg _) (fun D => (hg D).2)) (by positivity)
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * (t * ∑ D, ‖v D‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun D _ => (hg D).1
    _ = t / 2 ^ m * ∑ g, ‖v g‖ ^ 2 := by ring
end main

section final
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

lemma dbDiag_idem (P : DB X m → Prop) [DecidablePred P] : dbDiag P * dbDiag P = dbDiag P := by
  unfold dbDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext D; split_ifs <;> simp

lemma dbDiag_herm (P : DB X m → Prop) [DecidablePred P] : (dbDiag P)ᴴ = dbDiag P := by
  unfold dbDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext D
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma noCol_iff (x : X) (D : DB X m) : NoCollision D ↔ ncP x D ∧ ¬ cxP x D := by
  constructor
  · intro h
    refine ⟨fun z z' _ _ hzz' h1 h2 => h z z' hzz' h1 h2, ?_⟩
    rintro ⟨z, hz, hzx, hne⟩
    exact h z x hz (by rw [hzx]; exact hne) hne hzx
  · rintro ⟨hn, hc⟩ a b hab ha hb
    by_cases hax : a = x
    · subst hax
      intro he
      exact hc ⟨b, fun h => hab h.symm, he.symm, ha⟩
    · by_cases hbx : b = x
      · subst hbx
        intro he
        exact hc ⟨a, hax, he, hb⟩
      · exact hn a b hax hbx hab ha hb

open Classical in
lemma noCol_decomp (x : X) :
    PiNoCol X m = dbDiag (ncP x) - dbDiag (ncP x) * dbDiag (cxP x) := by
  unfold PiNoCol dbDiag
  rw [Matrix.diagonal_mul_diagonal]
  ext D D'
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hDD : D = D'
  · subst hDD
    simp only [if_true]
    have := noCol_iff x D
    by_cases h1 : ncP x D <;> by_cases h2 : cxP x D <;> simp [this, h1, h2]
  · simp [hDD]

lemma ncP_congr (x : X) (D D' : DB X m) (h : ∀ z, z ≠ x → D z = D' z) (hn : ncP x D) : ncP x D' := by
  intro z z' hz hz' hzz' h1 h2
  rw [← h z hz] at h1 ⊢
  rw [← h z' hz'] at h2 ⊢
  exact hn z z' hz hz' hzz' h1 h2



lemma gen_decomp {G : Type} [Fintype G] [DecidableEq G] (Pt SQ N N' Cx SP : Matrix G G ℂ)
    (hN : N = N' - N' * Cx) (hcomm : SQ * N' = N' * SQ) (hz : SQ * SP = 0) :
    Pt * SQ * N * SP * Pt = -(Pt * (SQ * (N' * (Cx * SP * Pt)))) := by
  have e1 : Pt * SQ * N' * SP * Pt = 0 := by
    rw [show Pt * SQ * N' * SP * Pt = Pt * (SQ * N') * SP * Pt by simp only [Matrix.mul_assoc], hcomm,
      show Pt * (N' * SQ) * SP * Pt = Pt * N' * (SQ * SP) * Pt by simp only [Matrix.mul_assoc], hz]
    simp
  have : Pt * SQ * (N' - N' * Cx) * SP * Pt = Pt * SQ * N' * SP * Pt - Pt * (SQ * (N' * (Cx * SP * Pt))) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hN, this, e1, zero_sub]

lemma gen_chain {G : Type} [Fintype G] [DecidableEq G] (Pt SQ N' K : Matrix G G ℂ) (c : ℝ)
    (n1 : opNorm Pt ≤ 1) (n2 : opNorm SQ ≤ 1) (n3 : opNorm N' ≤ 1) (n4 : opNorm K ≤ c) :
    opNorm (Pt * (SQ * (N' * K))) ≤ c := by
  have b3 : opNorm (N' * K) ≤ c :=
    calc opNorm (N' * K) ≤ opNorm N' * opNorm K := opNorm_mul_le' _ _
      _ ≤ 1 * c := mul_le_mul n3 n4 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _
  have b2 : opNorm (SQ * (N' * K)) ≤ c :=
    calc opNorm (SQ * (N' * K)) ≤ opNorm SQ * opNorm (N' * K) := opNorm_mul_le' _ _
      _ ≤ 1 * c := mul_le_mul n2 b3 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _
  calc opNorm (Pt * (SQ * (N' * K))) ≤ opNorm Pt * opNorm (SQ * (N' * K)) := opNorm_mul_le' _ _
      _ ≤ 1 * c := mul_le_mul n1 b2 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _

lemma hQ1 : (1 - hatZeroProj m) * (1 - hatZeroProj m) = 1 - hatZeroProj m := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hz_idem, sub_self, sub_zero]

lemma hQ2 : (1 - hatZeroProj m)ᴴ = 1 - hatZeroProj m := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hz_herm]

lemma hQP : (1 - hatZeroProj m) * hatZeroProj m = 0 := by
  rw [sub_mul, one_mul, hz_idem, sub_self]

open Classical in
lemma main_bound (t : ℕ) (x : X) :
    opNorm (PiSize X m t * siteOp x (1 - hatZeroProj m) * PiNoCol X m * siteOp x (hatZeroProj m) *
      PiSize X m t) ≤ Real.sqrt (t / 2 ^ m) := by
  have hz : (siteOp x (1 - hatZeroProj m) * siteOp x (hatZeroProj m) : Matrix (DB X m) (DB X m) ℂ) = 0 := by
    rw [siteOp_mul, hQP, siteOp_zero]
  have hcomm : siteOp x (1 - hatZeroProj m) * dbDiag (ncP (m := m) x)
      = dbDiag (ncP (m := m) x) * siteOp x (1 - hatZeroProj m) := by
    unfold dbDiag
    apply siteOp_diag_comm
    intro D D' h
    have h' : ∀ z, z ≠ x → D' z = D z := fun z hz => (h z hz).symm
    by_cases h1 : ncP x D
    · rw [if_pos h1, if_pos (ncP_congr x D D' h h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (ncP_congr x D' D h' h2))]
  rw [gen_decomp _ _ _ _ _ _ (noCol_decomp x) hcomm hz, opNorm_neg']
  apply gen_chain
  · exact opNorm_proj_le_one _ (dbDiag_idem _) (dbDiag_herm _)
  · apply opNorm_proj_le_one
    · rw [siteOp_mul, hQ1]
    · rw [siteOp_conjTranspose, hQ2]
  · exact opNorm_proj_le_one _ (dbDiag_idem _) (dbDiag_herm _)
  · exact key_norm x t

end final

lemma num_bound (m t : ℕ) : Real.sqrt ((t : ℝ) / 2 ^ m) ≤ (2 : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.sqrt t := by
  have hr : (0 : ℝ) ≤ (2 : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.sqrt t := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨hr, ?_⟩
  have e : ((2 : ℝ) ^ (-((m : ℝ) - 1) / 2)) ^ 2 = 2 * ((2 : ℝ) ^ m)⁻¹ := by
    have h2 : (-((m : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ)) = -(m : ℝ) + 1 := by push_cast; ring
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((m : ℝ) - 1) / 2)) 2, ← Real.rpow_mul (by norm_num), h2,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_one]
    ring
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t), e]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [div_eq_mul_inv]
  have hi : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
  nlinarith [mul_nonneg ht hi]

theorem solution {X : Type} [Fintype X] [DecidableEq X] (m t : ℕ) (x : X) :
    opNorm (PiSize X m t * siteOp x (1 - hatZeroProj m) * PiNoCol X m * siteOp x (hatZeroProj m) *
      PiSize X m t) ≤ (2 : ℝ) ^ (-((m : ℝ) - 1) / 2) * Real.sqrt t :=
  (main_bound t x).trans (num_bound m t)
