-- Prove2me | solution 1 for FocusSetRB.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:00:14.496309+00:00
-- url     : https://prove2.me/submissions/e8193230-c52b-4eb4-b3b7-0f0c13e3e912

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_e1.hex_e6.Def_FocusSetRB_W
import Theorems.hex_db.hex_bf.Thm_FocusSetRB_lemma_11

open FocusSetRB Matrix Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  simpa [muStar, Fintype.sum_bool, add_comm] using hF.2.2.1

private lemma muStar_mul_piBar {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    muStar y s * piBar y s a = y s a := by
  unfold muStar piBar
  split_ifs with h
  · field_simp [h.ne']
  · have h0 : y s false + y s true = 0 :=
      le_antisymm (not_lt.mp h) (add_nonneg (hy0 s false) (hy0 s true))
    have hf : y s false = 0 := by linarith [hy0 s false, hy0 s true]
    have ht : y s true = 0 := by linarith [hy0 s false, hy0 s true]
    cases a <;> simp [hf, ht]

private lemma muStar_vecMul_Ppi {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : muStar y ᵥ* Ppi M y = muStar y := by
  ext s
  have hy0 := hF.2.2.2
  calc (muStar y ᵥ* Ppi M y) s
      = ∑ s', ∑ a : Bool, (muStar y s' * piBar y s' a) * M.P s' a s := by
          simp only [vecMul, dotProduct, Ppi, of_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ s', ∑ a : Bool, y s' a * M.P s' a s := by
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => ?_
          rw [muStar_mul_piBar hy0]
    _ = ∑ a : Bool, y s a := hF.2.1 s
    _ = muStar y s := by simp [muStar, add_comm]

private lemma lyapunov_eq {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hsum : Summable (fun k : ℕ => (Ppi M y - Xi y) ^ k * ((Ppi M y)ᵀ - (Xi y)ᵀ) ^ k)) :
    (Ppi M y - Xi y) * W M y * ((Ppi M y)ᵀ - (Xi y)ᵀ) = W M y - 1 := by
  set A : Matrix S S ℝ := Ppi M y - Xi y
  set B : Matrix S S ℝ := (Ppi M y)ᵀ - (Xi y)ᵀ
  set T : ℕ → Matrix S S ℝ := fun k => A ^ k * B ^ k
  have hsum_entry : ∀ i j : S, Summable (fun k : ℕ => T k i j) :=
    fun i j => Pi.summable.mp (Pi.summable.mp hsum i) j
  have hW_entry : ∀ i j : S, W M y i j = ∑' k : ℕ, T k i j := by
    intro i j
    let ev : Matrix S S ℝ →+ ℝ :=
      { toFun := fun M => M i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hev : Continuous ev := (continuous_apply j).comp (continuous_apply i)
    exact (hsum.hasSum.map ev hev).tsum_eq.symm
  have hshift : ∀ i j : S, ∑' k : ℕ, T (k + 1) i j = W M y i j - (1 : Matrix S S ℝ) i j := by
    intro i j
    rw [hW_entry i j, (hsum_entry i j).tsum_eq_zero_add]
    have hT0 : T 0 = 1 := by simp [T]
    rw [hT0]
    ring
  ext i j
  rw [Matrix.sub_apply, ← hshift i j]
  have hterm : ∀ k : ℕ, T (k + 1) i j = ∑ r, ∑ t, A i r * T k r t * B t j := by
    intro k
    have hmul : T (k + 1) = A * T k * B := by
      simp only [T]
      rw [pow_succ' A k, pow_succ B k]
      simp only [Matrix.mul_assoc]
    rw [hmul, mul_apply]
    simp_rw [mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hterm' : ∀ k : ℕ, T (k + 1) i j = ∑ r, ∑ t, A i r * (T k r t * B t j) := by
    intro k
    rw [hterm k]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  calc ((A * W M y * B) i j)
      = ∑ t, (∑ r, A i r * W M y r t) * B t j := by simp only [mul_apply]
    _ = ∑ r, ∑ t, A i r * ((∑' k, T k r t) * B t j) := by
          simp_rw [Finset.sum_mul, mul_assoc, hW_entry]
          exact Finset.sum_comm
    _ = ∑ r, ∑ t, ∑' k, A i r * (T k r t * B t j) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
          rw [← tsum_mul_right, ← tsum_mul_left]
    _ = ∑ r, ∑' k, ∑ t, A i r * (T k r t * B t j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Summable.tsum_finsetSum fun t _ => ((hsum_entry r t).mul_right (B t j)).mul_left (A i r)]
    _ = ∑' k, ∑ r, ∑ t, A i r * (T k r t * B t j) := by
          rw [Summable.tsum_finsetSum fun r _ =>
            summable_sum fun t _ => ((hsum_entry r t).mul_right (B t j)).mul_left (A i r)]
    _ = ∑' k, T (k + 1) i j := tsum_congr fun k => (hterm' k).symm

private lemma lamW_bddAbove (M : SingleArmMDP S) (y : S → Bool → ℝ) :
    BddAbove (Set.range fun u : {u : S → ℝ // ∑ s, u s ^ 2 = 1} => u.1 ⬝ᵥ (W M y *ᵥ u.1)) := by
  refine ⟨∑ s, ∑ t, |W M y s t|, ?_⟩
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  have hu1 : ∀ s, |u s| ≤ 1 := by
    intro s
    have hsq : u s ^ 2 ≤ 1 := by
      calc u s ^ 2 ≤ ∑ t, u t ^ 2 :=
            Finset.single_le_sum (fun t _ => sq_nonneg (u t)) (Finset.mem_univ s)
        _ = 1 := hu
    have h1 : |u s| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (u s)]
  calc u ⬝ᵥ (W M y *ᵥ u)
      = ∑ s, ∑ t, u s * (W M y s t * u t) := by simp only [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ s, ∑ t, |u s * (W M y s t * u t)| :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => le_abs_self _
    _ ≤ ∑ s, ∑ t, |W M y s t| := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |W M y s t| * |u t| ≤ |W M y s t| :=
          mul_le_of_le_one_right (abs_nonneg _) (hu1 t)
        have h2 : |u s| * (|W M y s t| * |u t|) ≤ |W M y s t| * |u t| :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hu1 s)
        linarith

private lemma one_le_lamW [Nonempty S] (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (hge1 : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u)) :
    1 ≤ lamW M y := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  let e : S → ℝ := Pi.single s0 1
  have he_sq : ∑ s, e s ^ 2 = 1 := by
    simp [e, Pi.single_apply]
  have he_dot : e ⬝ᵥ e = 1 := by
    simp [dotProduct, e, Pi.single_apply]
  calc (1 : ℝ)
      = e ⬝ᵥ e := he_dot.symm
    _ ≤ e ⬝ᵥ (W M y *ᵥ e) := hge1 e
    _ ≤ lamW M y := le_ciSup (lamW_bddAbove M y) ⟨e, he_sq⟩

private lemma quad_le_lamW [Nonempty S] (M : SingleArmMDP S) (y : S → Bool → ℝ)
    (u : S → ℝ) : u ⬝ᵥ (W M y *ᵥ u) ≤ lamW M y * (u ⬝ᵥ u) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < u ⬝ᵥ u := by
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hu
      calc 0 < u s * u s := mul_self_pos.mpr hs
        _ ≤ ∑ t, u t * u t :=
            Finset.single_le_sum (fun t _ => mul_self_nonneg (u t)) (Finset.mem_univ s)
    set r : ℝ := Real.sqrt (u ⬝ᵥ u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hpos.le
    let u0 : S → ℝ := r⁻¹ • u
    have hu0_sq : ∑ s, u0 s ^ 2 = 1 := by
      have hsum_sq : ∑ s, u s ^ 2 = u ⬝ᵥ u := by
        simp only [dotProduct, sq]
      simp only [u0, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsum_sq, ← hr_sq]
      field_simp [hr_pos.ne']
    have hle : u0 ⬝ᵥ (W M y *ᵥ u0) ≤ lamW M y :=
      le_ciSup (lamW_bddAbove M y) ⟨u0, hu0_sq⟩
    have hscale : u0 ⬝ᵥ (W M y *ᵥ u0) = (r ^ 2)⁻¹ * (u ⬝ᵥ (W M y *ᵥ u)) := by
      simp only [u0, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hscale, hr_sq, inv_mul_le_iff₀ hpos] at hle
    linarith

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    (v : S → ℝ) (hv0 : ∀ s, 0 ≤ v s) (hv1 : ∑ s, v s = 1) :
    normW M y (v ᵥ* Ppi M y - muStar y) ≤
      (1 - 1 / (2 * lamW M y)) * normW M y (v - muStar y) := by
  obtain ⟨hsum, _, hge1⟩ := FocusSetRB.lemma_11 M hα0 hα1 hy hU
  have hF : LPFeasible M α y := hy.1
  have hlam1 : 1 ≤ lamW M y := one_le_lamW M y hge1
  have hlam_pos : 0 < lamW M y := by linarith
  have hcoeff_nonneg : 0 ≤ 1 - 1 / (2 * lamW M y) := by
    have : 1 / (2 * lamW M y) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set u : S → ℝ := v - muStar y
  have hu_sum : ∑ s, u s = 0 := by
    simp only [u, Pi.sub_apply, Finset.sum_sub_distrib, hv1, muStar_sum_one hF, sub_self]
  have hu_Xi : u ᵥ* Xi y = 0 := by
    ext s
    simp only [vecMul, dotProduct, Xi, of_apply, ← Finset.sum_mul, hu_sum, zero_mul, Pi.zero_apply]
  have hdiff : v ᵥ* Ppi M y - muStar y = u ᵥ* (Ppi M y - Xi y) := by
    calc v ᵥ* Ppi M y - muStar y
        = v ᵥ* Ppi M y - muStar y ᵥ* Ppi M y := by rw [muStar_vecMul_Ppi hF]
      _ = u ᵥ* Ppi M y := by rw [sub_vecMul]
      _ = u ᵥ* Ppi M y - u ᵥ* Xi y := by rw [hu_Xi, sub_zero]
      _ = u ᵥ* (Ppi M y - Xi y) := by rw [vecMul_sub]
  have hlyap : (Ppi M y - Xi y) * W M y * ((Ppi M y)ᵀ - (Xi y)ᵀ) = W M y - 1 :=
    lyapunov_eq hsum
  have hquad_step :
      (v ᵥ* Ppi M y - muStar y) ⬝ᵥ (W M y *ᵥ (v ᵥ* Ppi M y - muStar y)) =
        u ⬝ᵥ (W M y *ᵥ u) - u ⬝ᵥ u := by
    rw [hdiff]
    set A : Matrix S S ℝ := Ppi M y - Xi y
    have hA_trans : Aᵀ = (Ppi M y)ᵀ - (Xi y)ᵀ := by simp [A, transpose_sub]
    calc (u ᵥ* A) ⬝ᵥ (W M y *ᵥ (u ᵥ* A))
        = u ⬝ᵥ (A *ᵥ (W M y *ᵥ (Aᵀ *ᵥ u))) := by
            rw [← dotProduct_mulVec, ← mulVec_transpose]
      _ = u ⬝ᵥ ((A * W M y * Aᵀ) *ᵥ u) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ ((W M y - 1) *ᵥ u) := by rw [hA_trans, hlyap]
      _ = u ⬝ᵥ (W M y *ᵥ u) - u ⬝ᵥ u := by
            rw [sub_mulVec, one_mulVec, dotProduct_sub]
  have hW_u_nonneg : 0 ≤ u ⬝ᵥ (W M y *ᵥ u) :=
    le_trans (Finset.sum_nonneg fun s _ => mul_self_nonneg (u s)) (hge1 u)
  have hW_step_nonneg : 0 ≤ (v ᵥ* Ppi M y - muStar y) ⬝ᵥ (W M y *ᵥ (v ᵥ* Ppi M y - muStar y)) :=
    le_trans (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (hge1 _)
  have hbound_uu : u ⬝ᵥ (W M y *ᵥ u) / lamW M y ≤ u ⬝ᵥ u := by
    rw [div_le_iff₀ hlam_pos]
    simpa [mul_comm] using quad_le_lamW M y u
  have hsq :
      (normW M y (v ᵥ* Ppi M y - muStar y)) ^ 2 ≤
        ((1 - 1 / (2 * lamW M y)) * normW M y u) ^ 2 := by
    rw [normW, normW, Real.sq_sqrt hW_step_nonneg, mul_pow, Real.sq_sqrt hW_u_nonneg, hquad_step]
    have h1 : u ⬝ᵥ (W M y *ᵥ u) - u ⬝ᵥ u ≤ (1 - 1 / lamW M y) * (u ⬝ᵥ (W M y *ᵥ u)) := by
      have : (1 - 1 / lamW M y) * (u ⬝ᵥ (W M y *ᵥ u)) =
          u ⬝ᵥ (W M y *ᵥ u) - u ⬝ᵥ (W M y *ᵥ u) / lamW M y := by ring
      linarith
    have h2 : 1 - 1 / lamW M y ≤ (1 - 1 / (2 * lamW M y)) ^ 2 := by
      have hsq_pos : 0 ≤ (1 / (2 * lamW M y)) ^ 2 := sq_nonneg _
      have hid : (1 - 1 / (2 * lamW M y)) ^ 2 =
          1 - 1 / lamW M y + (1 / (2 * lamW M y)) ^ 2 := by ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hW_u_nonneg)
  have h_lhs_nn : 0 ≤ normW M y (v ᵥ* Ppi M y - muStar y) := Real.sqrt_nonneg _
  have h_rhs_nn : 0 ≤ (1 - 1 / (2 * lamW M y)) * normW M y u :=
    mul_nonneg hcoeff_nonneg (Real.sqrt_nonneg _)
  nlinarith
