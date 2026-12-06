-- Prove2me | solution 1 for GlobalTheory.T.minorProduct_torusWeight_block_translates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:21.335386+00:00
-- url     : https://prove2.me/submissions/a7fad76f-dd61-4a4e-bc69-a6a0f835800b

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_22.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslatesStatement
import Theorems.hex_8a.hex_60.Thm_GlobalTheory_MinorWeight_Filt_bot
import Theorems.hex_65.hex_e9.Thm_GlobalTheory_MinorWeight_Filt_mono
import Theorems.hex_39.hex_74.Thm_GlobalTheory_MinorWeight_Filt_mul_left
import Theorems.hex_be.hex_77.Thm_GlobalTheory_MinorWeight_Filt_prod
import Theorems.hex_5b.hex_93.Thm_GlobalTheory_MinorWeight_Filt_sum
import Theorems.hex_0c.hex_9a.Thm_GlobalTheory_MinorWeight_Filt_zero
import Theorems.hex_bf.hex_98.Thm_GlobalTheory_MinorWeight_det_mul_eq_sum
import Theorems.hex_a7.hex_8b.Thm_GlobalTheory_MinorWeight_filt_varF
import Theorems.hex_31.hex_76.Thm_GlobalTheory_MinorWeight_good_mnr_ne
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_MinorWeight_good_mul
import Theorems.hex_c6.hex_bc.Thm_GlobalTheory_MinorWeight_good_pow
import Theorems.hex_79.hex_6b.Thm_GlobalTheory_MinorWeight_good_prod
import Theorems.hex_af.hex_6a.Thm_GlobalTheory_MinorWeight_subs_mnr
import Theorems.hex_ec.hex_bd.Thm_GlobalTheory_MinorWeight_subs_varF
import Theorems.hex_d3.hex_a3.Thm_GlobalTheory_MinorWeight_sum_le_sum_of_injective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem good_mnr_self (τ : D.what₂.Tau) (p p₀ k : ℕ) (hp : p₀ = 0 ∨ p₀ = p) (r : Fin k → ℕ) :
    ∃ e, Good τ p (mnr τ p₀ k r : MvPolynomial (FVar D m n) ℂ) e := by
  classical
  by_cases hk : ∀ β : Fin k, p₀ + β < m
  swap
  · push_neg at hk
    obtain ⟨β, hβ⟩ := hk
    have h0 : (mnr τ p₀ k r : MvPolynomial (FVar D m n) ℂ) = 0 := by
      unfold mnr
      refine Matrix.det_eq_zero_of_column_eq_zero β fun α => ?_
      simp [varF, not_lt.2 hβ]
    rw [h0]
    exact ⟨0, fun c l _ _ => by simp, fun c _ _ => by simpa using Filt.bot τ _⟩
  let col : Fin k → Fin m := fun β => ⟨p₀ + β, hk β⟩
  have hs : ∀ c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ, ∀ α β : Fin k,
      subs c (varF τ (p₀ + β) (r α) : MvPolynomial (FVar D m n) ℂ) =
        ∑ b : Fin m, varF τ b (r α) * MvPolynomial.C (c τ b (col β)) := fun c α β => subs_varF c τ (col β) (r α)
  refine ⟨fun a => ∑ β : Fin k, if col β = a then 1 else 0, fun c l _ hl => ?_, fun c _ hb => ?_⟩
  · have h1 : ∏ a, l a ^ (∑ β : Fin k, if col β = a then 1 else 0) = ∏ β, l (col β) := by
      simp only [← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun β _ => ?_
      simp
    rw [subs_mnr, h1, MvPolynomial.smul_eq_C_mul, map_prod]
    unfold mnr
    rw [← Matrix.det_mul_row]
    congr 1
    ext1 α β
    simp only [Matrix.of_apply]
    rw [hs, Finset.sum_eq_single (col β)]
    · simp [hl, col, mul_comm]
    · intro b _ hb
      simp [hl, Matrix.diagonal_apply_ne _ hb]
    · simp
  · have h1 : ∑ a : Fin m, (a : ℕ) * (∑ β : Fin k, if col β = a then 1 else 0) = ∑ β : Fin k, (p₀ + β) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp [col]
    have h2 : (Matrix.of fun α β : Fin k => subs c (varF τ (p₀ + β) (r α) : MvPolynomial (FVar D m n) ℂ)) =
        (Matrix.of fun (α : Fin k) (b : Fin m) => (varF τ b (r α) : MvPolynomial (FVar D m n) ℂ)) *
        (Matrix.of fun (b : Fin m) (β : Fin k) => (MvPolynomial.C (c τ b (col β)) : MvPolynomial (FVar D m n) ℂ)) := by
      ext1 α β
      simp only [Matrix.of_apply, Matrix.mul_apply, hs]
    rw [subs_mnr, h1, h2, det_mul_eq_sum]
    refine Filt.sum _ _ fun f _ => ?_
    by_cases hge : ∀ β, p₀ ≤ (f β : ℕ)
    swap
    · push_neg at hge
      obtain ⟨β, hβ⟩ := hge
      rcases hp with rfl | rfl
      · omega
      · rw [Finset.prod_eq_zero (Finset.mem_univ β), zero_mul]
        · exact Filt.zero τ _
        · simp [hb (col β) (f β) hβ (by simp [col])]
    by_cases hinj : Function.Injective f
    swap
    · obtain ⟨β, β', h, hne⟩ := Function.not_injective_iff.1 hinj
      rw [Matrix.det_zero_of_column_eq hne (fun α => by simp [h]), mul_zero]
      exact Filt.zero τ _
    refine Filt.mul_left _ (Filt.mono (N := ∑ β, (f β : ℕ)) ?_ ?_)
    · rw [Matrix.det_apply']
      refine Filt.sum _ _ fun σ _ => Filt.mul_left _ (Filt.prod _ _ _ fun β _ => ?_)
      simpa using filt_varF τ _ _
    · have h3 := sum_le_sum_of_injective (fun β => (f β : ℕ) - p₀) (fun β β' h => hinj (Fin.ext (by
        have := hge β; have := hge β'; simp only at h; omega)))
      have h4 : ∑ β, (f β : ℕ) = ∑ β : Fin k, (p₀ + ((f β : ℕ) - p₀)) :=
        Finset.sum_congr rfl fun β _ => by have := hge β; omega
      rw [h4, Finset.sum_add_distrib, Finset.sum_add_distrib]
      omega
end GlobalTheory.MinorWeight
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem good_delta (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau) :
    ∃ e, Good τ (p τ) (delta p q ap am : MvPolynomial (FVar D m n) ℂ) e := by
  unfold delta deltaAt
  refine good_prod _ _ fun ρ _ => good_mul (good_prod _ _ fun i _ => good_pow ?_ _) (good_prod _ _ fun i _ => good_pow ?_ _)
  · have h : (minorPlus ρ (i + 1) : MvPolynomial (FVar D m n) ℂ) = mnr ρ 0 (i + 1) (fun α => α) := by
      simp [minorPlus, mnr]
    rw [h]
    by_cases hρ : ρ = τ
    · subst hρ; exact good_mnr_self _ _ _ _ (Or.inl rfl) _
    · exact good_mnr_ne hρ _ _ _ _
  · have h : (minorMinus ρ (p ρ) (i + 1) : MvPolynomial (FVar D m n) ℂ) =
        mnr ρ (p ρ) (i + 1) (fun α => n - (i + 1) + α) := rfl
    rw [h]
    by_cases hρ : ρ = τ
    · subst hρ; exact good_mnr_self _ _ _ _ (Or.inr rfl) _
    · exact good_mnr_ne hρ _ _ _ _
end GlobalTheory.MinorWeight
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem delta_torus_weight : ∀ (D : D7) (m n : ℕ) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau), ∃ e : Fin m → ℕ, (∀ (c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (l : Fin m → ℂ), (∀ ρ, ρ ≠ τ → c ρ = 1) → c τ = Matrix.diagonal l → MvPolynomial.aeval (fun v : FVar D m n => ∑ b, c v.1 b v.2.1 • (MvPolynomial.X (v.1, b, v.2.2) : MvPolynomial (FVar D m n) ℂ)) (delta p q ap am : MvPolynomial (FVar D m n) ℂ) = (∏ a, l a ^ e a) • (delta p q ap am : MvPolynomial (FVar D m n) ℂ)) ∧ ∀ c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ, (∀ ρ, ρ ≠ τ → c ρ = 1) → (∀ a b : Fin m, (b : ℕ) < p τ → p τ ≤ (a : ℕ) → c τ b a = 0) → ∀ s ∈ (MvPolynomial.aeval (fun v : FVar D m n => ∑ b, c v.1 b v.2.1 • (MvPolynomial.X (v.1, b, v.2.2) : MvPolynomial (FVar D m n) ℂ)) (delta p q ap am : MvPolynomial (FVar D m n) ℂ)).support, ∑ a : Fin m, (a : ℕ) * e a ≤ ∑ a : Fin m, ∑ j : Fin n, (a : ℕ) * s (τ, a, j) :=
  fun _ _ _ p q ap am τ => good_delta p q ap am τ
end GlobalTheory.MinorWeight
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (m n : ℕ) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) (τ : D.what₂.Tau), ∃ e : Fin m → ℕ, (∀ (c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (l : Fin m → ℂ), (∀ ρ, ρ ≠ τ → c ρ = 1) → c τ = Matrix.diagonal l → MvPolynomial.aeval (fun v : FVar D m n => ∑ b, c v.1 b v.2.1 • (MvPolynomial.X (v.1, b, v.2.2) : MvPolynomial (FVar D m n) ℂ)) (delta p q ap am : MvPolynomial (FVar D m n) ℂ) = (∏ a, l a ^ e a) • (delta p q ap am : MvPolynomial (FVar D m n) ℂ)) ∧ ∀ c : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ, (∀ ρ, ρ ≠ τ → c ρ = 1) → (∀ a b : Fin m, (b : ℕ) < p τ → p τ ≤ (a : ℕ) → c τ b a = 0) → ∀ s ∈ (MvPolynomial.aeval (fun v : FVar D m n => ∑ b, c v.1 b v.2.1 • (MvPolynomial.X (v.1, b, v.2.2) : MvPolynomial (FVar D m n) ℂ)) (delta p q ap am : MvPolynomial (FVar D m n) ℂ)).support, ∑ a : Fin m, (a : ℕ) * e a ≤ ∑ a : Fin m, ∑ j : Fin n, (a : ℕ) * s (τ, a, j) := by
  first | exact @GlobalTheory.MinorWeight.delta_torus_weight | exact GlobalTheory.MinorWeight.delta_torus_weight | (intros; apply GlobalTheory.MinorWeight.delta_torus_weight <;> assumption)
