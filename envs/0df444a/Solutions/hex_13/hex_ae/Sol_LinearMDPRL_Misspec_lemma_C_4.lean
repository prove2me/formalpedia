-- Prove2me | solution 1 for LinearMDPRL.Misspec.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:26:43.113357+00:00
-- url     : https://prove2.me/submissions/cb1fe3f9-028d-4312-a08d-138bc0cad843

import Mathlib
import Definitions.hex_fc.hex_8b.Def_LinearMDPRL_Linear_LSVIUCB

open Matrix

universe u v



namespace P2M_13aeaec6

lemma quad_form {d : ℕ} {ι : Type*} (s : Finset ι) (w : ι → Fin d → ℝ) (lam : ℝ)
    (u : Fin d → ℝ) :
    u ⬝ᵥ ((∑ τ ∈ s, vecMulVec (w τ) (w τ) + lam • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u)
      = ∑ τ ∈ s, (w τ ⬝ᵥ u) ^ 2 + lam * (u ⬝ᵥ u) := by
  rw [add_mulVec, sum_mulVec, dotProduct_add, dotProduct_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro τ _
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm u (w τ)]
    ring
  · rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

end P2M_13aeaec6

theorem solution {S : Type u} {A : Type v} (d H K : ℕ) (φ : S → A → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (hlam : 0 < lam) (xs : ℕ → ℕ → S) (as : ℕ → ℕ → A) (B : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ τ, |ε τ| ≤ B) :
    ∀ h ∈ Finset.Icc 1 H, ∀ k ∈ Finset.Icc 1 K, ∀ v : Fin d → ℝ,
      |v ⬝ᵥ (LinearMDPRL.Linear.gram φ lam xs as k h)⁻¹ *ᵥ
          ∑ τ ∈ Finset.Ico 1 k, ε τ • WithLp.ofLp (φ (xs τ h) (as τ h))|
        ≤ B * Real.sqrt (d * k * (v ⬝ᵥ (LinearMDPRL.Linear.gram φ lam xs as k h)⁻¹ *ᵥ v)) := by
  intro h _ k hk v
  set Λ := LinearMDPRL.Linear.gram φ lam xs as k h with hΛ
  set w : ℕ → Fin d → ℝ := fun τ => WithLp.ofLp (φ (xs τ h) (as τ h)) with hw
  have hΛdef : Λ = ∑ τ ∈ Finset.Ico 1 k, vecMulVec (w τ) (w τ)
      + lam • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
  have hq : ∀ u, u ⬝ᵥ (Λ *ᵥ u) = ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2 + lam * (u ⬝ᵥ u) := by
    intro u; rw [hΛdef]; exact P2M_13aeaec6.quad_form _ _ _ _
  have hinj : Function.Injective Λ.mulVec := by
    intro a b hab
    have h0 : Λ *ᵥ (a - b) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr hab
    have h1 := hq (a - b)
    rw [h0, dotProduct_zero] at h1
    have hs : 0 ≤ ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ (a - b)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hd : 0 ≤ (a - b) ⬝ᵥ (a - b) := by
      unfold dotProduct; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    have : (a - b) ⬝ᵥ (a - b) = 0 := by
      by_contra hne
      have : 0 < lam * ((a - b) ⬝ᵥ (a - b)) := mul_pos hlam (lt_of_le_of_ne hd (Ne.symm hne))
      linarith
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp this)
  have hdet : IsUnit Λ.det := (isUnit_iff_isUnit_det Λ).mp (mulVec_injective_iff_isUnit.mp hinj)
  set u := v ᵥ* Λ⁻¹ with hu
  have h1 : ∀ z, v ⬝ᵥ (Λ⁻¹ *ᵥ z) = u ⬝ᵥ z := fun z => dotProduct_mulVec _ _ _
  have h2 : u ᵥ* Λ = v := by rw [hu, vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
  have h3 : u ⬝ᵥ (Λ *ᵥ u) = v ⬝ᵥ (Λ⁻¹ *ᵥ v) := by
    rw [dotProduct_mulVec, h2, h1, dotProduct_comm]
  -- the main estimate
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hε 0)
  have hsumle : ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2 ≤ v ⬝ᵥ (Λ⁻¹ *ᵥ v) := by
    rw [← h3, hq u]
    have hd : 0 ≤ u ⬝ᵥ u := by
      unfold dotProduct; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    nlinarith
  have hQ : 0 ≤ v ⬝ᵥ (Λ⁻¹ *ᵥ v) :=
    le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsumle
  have hLHS : v ⬝ᵥ (Λ⁻¹ *ᵥ ∑ τ ∈ Finset.Ico 1 k, ε τ • w τ)
      = ∑ τ ∈ Finset.Ico 1 k, ε τ * (w τ ⬝ᵥ u) := by
    rw [h1, dotProduct_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  show |v ⬝ᵥ (Λ⁻¹ *ᵥ ∑ τ ∈ Finset.Ico 1 k, ε τ • w τ)| ≤ B * Real.sqrt (d * k * (v ⬝ᵥ (Λ⁻¹ *ᵥ v)))
  rw [hLHS]
  -- bound by B * Σ |w τ ⬝ᵥ u|
  have hstep1 : |∑ τ ∈ Finset.Ico 1 k, ε τ * (w τ ⬝ᵥ u)|
      ≤ B * ∑ τ ∈ Finset.Ico 1 k, |w τ ⬝ᵥ u| := by
    calc |∑ τ ∈ Finset.Ico 1 k, ε τ * (w τ ⬝ᵥ u)|
        ≤ ∑ τ ∈ Finset.Ico 1 k, |ε τ * (w τ ⬝ᵥ u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ τ ∈ Finset.Ico 1 k, |ε τ| * |w τ ⬝ᵥ u| := by
          apply Finset.sum_congr rfl; intro τ _; rw [abs_mul]
      _ ≤ ∑ τ ∈ Finset.Ico 1 k, B * |w τ ⬝ᵥ u| := by
          apply Finset.sum_le_sum; intro τ _
          exact mul_le_mul_of_nonneg_right (hε τ) (abs_nonneg _)
      _ = B * ∑ τ ∈ Finset.Ico 1 k, |w τ ⬝ᵥ u| := by rw [Finset.mul_sum]
  -- Cauchy-Schwarz
  have hstep2 : ∑ τ ∈ Finset.Ico 1 k, |w τ ⬝ᵥ u|
      ≤ Real.sqrt ((Finset.Ico 1 k).card * ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 k) (f := fun τ => |w τ ⬝ᵥ u|)
    simpa [sq_abs] using this
  have hcard : ((Finset.Ico 1 k).card : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.card_Ico]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.cast_sub hk1]; simp
  have hstep3 : ((Finset.Ico 1 k).card : ℝ) * ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2
      ≤ (d : ℝ) * k * (v ⬝ᵥ (Λ⁻¹ *ᵥ v)) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0
      have : ∀ τ, w τ ⬝ᵥ u = 0 := fun τ => by simp [dotProduct]
      simp
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      have hS : 0 ≤ ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [hcard]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc ((k : ℝ) - 1) * ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2
          ≤ (k : ℝ) * ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2 := by nlinarith
        _ ≤ (k : ℝ) * (v ⬝ᵥ (Λ⁻¹ *ᵥ v)) := mul_le_mul_of_nonneg_left hsumle hk0
        _ ≤ (d : ℝ) * k * (v ⬝ᵥ (Λ⁻¹ *ᵥ v)) := by
          have : 0 ≤ (k : ℝ) * (v ⬝ᵥ (Λ⁻¹ *ᵥ v)) := mul_nonneg hk0 hQ
          nlinarith
  calc |∑ τ ∈ Finset.Ico 1 k, ε τ * (w τ ⬝ᵥ u)|
      ≤ B * ∑ τ ∈ Finset.Ico 1 k, |w τ ⬝ᵥ u| := hstep1
    _ ≤ B * Real.sqrt ((Finset.Ico 1 k).card * ∑ τ ∈ Finset.Ico 1 k, (w τ ⬝ᵥ u) ^ 2) :=
        mul_le_mul_of_nonneg_left hstep2 hB
    _ ≤ B * Real.sqrt ((d : ℝ) * k * (v ⬝ᵥ (Λ⁻¹ *ᵥ v))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstep3) hB
