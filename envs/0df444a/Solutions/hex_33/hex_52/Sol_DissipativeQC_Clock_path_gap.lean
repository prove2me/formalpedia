-- Prove2me | solution 1 for DissipativeQC.Clock.path_gap
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T10:38:51.269476+00:00
-- url     : https://prove2.me/submissions/89cba5ad-df9e-4bd4-b285-b96bb4c8f6e7

import Definitions.hex_9d.hex_e9.Def_DissipativeQC_Clock_Model

noncomputable section
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

namespace PathGapProof

open DissipativeQC.Clock Matrix

/-- `θ = π/(T+1)`. -/
def θ (T : ℕ) : ℝ := Real.pi / ((T : ℝ) + 1)

/-- The argument `(2n+1)kθ/2` of the `n`-th entry of the `k`-th eigenvector. -/
def arg (T k n : ℕ) : ℝ := (2 * (n : ℝ) + 1) * (k : ℝ) * θ T / 2

/-- Entries of the `k`-th eigenvector. -/
def w (T k n : ℕ) : ℝ := Real.cos (arg T k n)

/-- The `k`-th eigenvalue `2(cos kθ − 1)`. -/
def lam (T k : ℕ) : ℝ := 2 * (Real.cos ((k : ℝ) * θ T) - 1)

theorem two_cos (x d : ℝ) : Real.cos (x - d) + Real.cos (x + d) = 2 * Real.cos d * Real.cos x := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem arg_succ (T k n : ℕ) : arg T k (n + 1) = arg T k n + (k : ℝ) * θ T := by
  unfold arg
  push_cast
  ring

theorem left_reflect (T k : ℕ) : Real.cos (arg T k 0 - (k : ℝ) * θ T) = Real.cos (arg T k 0) := by
  rw [show arg T k 0 - (k : ℝ) * θ T = -arg T k 0 by unfold arg; push_cast; ring, Real.cos_neg]

theorem right_reflect (T k : ℕ) : Real.cos (arg T k T + (k : ℝ) * θ T) = Real.cos (arg T k T) := by
  have hθ : θ T * ((T : ℝ) + 1) = Real.pi := by
    unfold θ
    field_simp
  have h1 : arg T k T + (k : ℝ) * θ T = (k : ℝ) * Real.pi + (k : ℝ) * θ T / 2 := by
    unfold arg
    linear_combination (k : ℝ) * hθ
  have h2 : arg T k T = (k : ℝ) * Real.pi - (k : ℝ) * θ T / 2 := by
    unfold arg
    linear_combination (k : ℝ) * hθ
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
  ring

theorem sum_fin_ite (T a : ℕ) (g : ℕ → ℝ) :
    ∑ t : Fin (T + 1), (if (t : ℕ) = a then g t else 0) = if a < T + 1 then g a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = a then g n else 0) (T + 1), Finset.sum_ite_eq']
  simp only [Finset.mem_range]

theorem entry (T k : ℕ) (s t : Fin (T + 1)) :
    pathMatrix T s t * w T k t =
      (if (t : ℕ) = s + 1 then w T k t else 0) + (if (t : ℕ) + 1 = s then w T k t else 0) -
        (if (t : ℕ) = s then
          ((if (s : ℕ) = 0 then (0 : ℝ) else 1) + (if (s : ℕ) = T then (0 : ℝ) else 1)) * w T k t
        else 0) := by
  unfold pathMatrix
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem path_mulVec (T k : ℕ) (hT : 1 ≤ T) :
    pathMatrix T *ᵥ (fun j : Fin (T + 1) => w T k j) =
      lam T k • (fun j : Fin (T + 1) => w T k j) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, entry]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_fin_ite T ((s : ℕ) + 1) (w T k)]
  have hC : ∑ t : Fin (T + 1), (if (t : ℕ) = s then
      ((if (s : ℕ) = 0 then (0 : ℝ) else 1) + (if (s : ℕ) = T then (0 : ℝ) else 1)) * w T k t
      else 0) =
      ((if (s : ℕ) = 0 then (0 : ℝ) else 1) + (if (s : ℕ) = T then (0 : ℝ) else 1)) * w T k s := by
    rw [sum_fin_ite T s (fun n => ((if (s : ℕ) = 0 then (0 : ℝ) else 1) +
      (if (s : ℕ) = T then (0 : ℝ) else 1)) * w T k n), if_pos s.isLt]
  rw [hC]
  have hs := s.isLt
  have hlam : lam T k * w T k s = 2 * Real.cos ((k : ℝ) * θ T) * w T k s - 2 * w T k s := by
    unfold lam; ring
  rw [hlam]
  obtain ⟨m, hm⟩ : ∃ m, (s : ℕ) = m := ⟨_, rfl⟩
  rw [hm] at hs ⊢
  rcases m with _ | m
  · -- left end
    have hB : ∑ t : Fin (T + 1), (if (t : ℕ) + 1 = 0 then w T k t else 0) = 0 :=
      Finset.sum_eq_zero fun t _ => by simp
    have hT0 : (0 : ℕ) ≠ T := by omega
    rw [hB, if_pos (by omega), if_pos rfl, if_neg hT0]
    have h := two_cos (arg T k 0) ((k : ℝ) * θ T)
    rw [left_reflect, ← arg_succ] at h
    unfold w
    linarith
  · have hB : ∑ t : Fin (T + 1), (if (t : ℕ) + 1 = m + 1 then w T k t else 0) = w T k m := by
      simp only [Nat.add_right_cancel_iff]
      rw [sum_fin_ite, if_pos (by omega)]
    rw [hB, if_neg (Nat.succ_ne_zero m)]
    have h := two_cos (arg T k (m + 1)) ((k : ℝ) * θ T)
    rw [← arg_succ, show arg T k (m + 1) - (k : ℝ) * θ T = arg T k m by rw [arg_succ]; ring] at h
    by_cases hmT : m + 1 = T
    · -- right end
      rw [if_neg (by omega), if_pos hmT]
      subst hmT
      rw [arg_succ, right_reflect] at h
      unfold w
      linarith
    · rw [if_pos (by omega), if_neg hmT]
      unfold w
      linarith

theorem w_ne_zero (T k : ℕ) (hk : k ≤ T) : (fun j : Fin (T + 1) => w T k j) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [Pi.zero_apply, Fin.val_zero, w] at h0
  have hpos : 0 < Real.cos (arg T k 0) := by
    apply Real.cos_pos_of_mem_Ioo
    have hθ : 0 < θ T := by unfold θ; positivity
    have hkθ : (k : ℝ) * θ T < Real.pi := by
      unfold θ
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have : (k : ℝ) ≤ T := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    constructor
    · unfold arg; push_cast
      nlinarith [Real.pi_pos, show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    · unfold arg; push_cast
      linarith
  linarith

theorem lam_eigen (T k : ℕ) (hT : 1 ≤ T) (hk : k ≤ T) :
    Module.End.HasEigenvector (Matrix.toLin' (pathMatrix T)) (lam T k)
      (fun j : Fin (T + 1) => w T k j) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact ⟨path_mulVec T k hT, w_ne_zero T k hk⟩

theorem lam_mem (T k : ℕ) (hk : k ≤ T) : (k : ℝ) * θ T ∈ Set.Icc 0 Real.pi := by
  have hθ : 0 < θ T := by unfold θ; positivity
  refine ⟨by positivity, ?_⟩
  unfold θ
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (k : ℝ) ≤ T := by exact_mod_cast hk
  nlinarith [Real.pi_pos]

theorem lam_injective (T : ℕ) : Function.Injective (fun k : Fin (T + 1) => lam T k) := by
  intro a b hab
  simp only [lam] at hab
  have hcos : Real.cos ((a : ℕ) * θ T) = Real.cos ((b : ℕ) * θ T) := by linarith
  have := Real.injOn_cos (lam_mem T a (by omega)) (lam_mem T b (by omega)) hcos
  have hθ : θ T ≠ 0 := by unfold θ; positivity
  have hab' : ((a : ℕ) : ℝ) = (b : ℕ) := mul_right_cancel₀ hθ this
  exact Fin.ext (by exact_mod_cast hab')

end PathGapProof

open DissipativeQC.Clock PathGapProof

theorem solution (T : ℕ) (hT : 1 ≤ T) :
    Module.End.HasEigenvalue (Matrix.toLin' (pathMatrix T)) 0 ∧
    Module.End.HasEigenvalue (Matrix.toLin' (pathMatrix T))
      (2 * (Real.cos (Real.pi / ((T : ℝ) + 1)) - 1)) ∧
    ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (pathMatrix T)) μ → μ ≠ 0 →
      μ ≤ 2 * (Real.cos (Real.pi / ((T : ℝ) + 1)) - 1) := by
  have h0 : lam T 0 = 0 := by simp [lam]
  have h1 : lam T 1 = 2 * (Real.cos (Real.pi / ((T : ℝ) + 1)) - 1) := by simp [lam, θ]
  refine ⟨?_, ?_, fun μ hμ hμ0 => ?_⟩
  · rw [← h0]
    exact Module.End.hasEigenvalue_of_hasEigenvector (lam_eigen T 0 hT (Nat.zero_le _))
  · rw [← h1]
    exact Module.End.hasEigenvalue_of_hasEigenvector (lam_eigen T 1 hT hT)
  · -- every eigenvalue is some `lam T k`
    obtain ⟨k, hk⟩ : ∃ k : Fin (T + 1), lam T k = μ := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
      let μs : Option (Fin (T + 1)) → ℝ := fun o => o.elim μ (fun k => lam T k)
      let vs : Option (Fin (T + 1)) → (Fin (T + 1) → ℝ) :=
        fun o => o.elim x (fun k => fun j : Fin (T + 1) => w T k j)
      have hinj : Function.Injective μs := by
        intro a b hab
        rcases a with _ | a <;> rcases b with _ | b
        · rfl
        · exact absurd hab.symm (hne b)
        · exact absurd hab (hne a)
        · exact congrArg some (lam_injective T hab)
      have hvec : ∀ o, Module.End.HasEigenvector (Matrix.toLin' (pathMatrix T)) (μs o) (vs o) := by
        intro o
        rcases o with _ | k
        · exact hx
        · exact lam_eigen T k hT (by omega)
      have hli := Module.End.eigenvectors_linearIndependent' _ μs hinj vs hvec
      have hcard := hli.fintype_card_le_finrank
      simp [Module.finrank_fin_fun] at hcard
    subst hk
    have hk0 : (k : ℕ) ≠ 0 := by
      intro h
      apply hμ0
      rw [show (k : ℕ) = 0 from h, h0]
    rw [← h1]
    unfold lam
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (x := (1 : ℕ) * θ T) (y := (k : ℕ) * θ T)
      (by unfold θ; positivity) (lam_mem T k (by omega)).2
      (by
        have hθ : 0 < θ T := by unfold θ; positivity
        have : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        push_cast
        nlinarith)
    linarith
