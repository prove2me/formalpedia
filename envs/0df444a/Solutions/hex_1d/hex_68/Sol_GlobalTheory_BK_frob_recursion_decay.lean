-- Prove2me | solution 1 for GlobalTheory.BK.frob_recursion_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:52.36701+00:00
-- url     : https://prove2.me/submissions/a925819c-9821-451d-94f1-c60b91e1eb3f

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
import Theorems.hex_9e.hex_9a.Thm_GlobalTheory_BK_FrobDecay_bd_mul
import Theorems.hex_03.hex_42.Thm_GlobalTheory_BK_FrobDecay_bd_sum
import Theorems.hex_a4.hex_9e.Thm_GlobalTheory_BK_FrobDecay_bd_C
import Theorems.hex_30.hex_e4.Thm_GlobalTheory_BK_FrobDecay_bd_le
import Theorems.hex_99.hex_5f.Thm_GlobalTheory_BK_FrobDecay_bd_mono
import Theorems.hex_70.hex_f2.Thm_GlobalTheory_BK_FrobDecay_bd_frob
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_BK_FrobDecay_bd_of_coeff_zero
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_60.hex_e9.Thm_GlobalTheory_BK_frob_mem_R
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_de.hex_36.Thm_GlobalTheory_BK_le_normR
import Theorems.hex_29.hex_1f.Thm_GlobalTheory_BK_rad_le_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_BK_rad_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory.BK.FrobDecay
namespace GlobalTheory.BK
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l a : ℕ) [Fact l.Prime] [NeZero a] (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℝ), 0 < k → ∀ (B : ZMod a → Matrix ι ι K⟦X⟧) (c : ZMod a → Matrix ι ι K) (Z : ℕ → ZMod a → Matrix ι ι K⟦X⟧), (∀ τ i j, B τ i j ∈ R O K l k) → (∀ τ, Z 0 τ = (c τ).map C) → (∀ n τ, Z (n + 1) τ = B τ * (Z n (τ - 1)).map (frob K l) * (c τ).map C) → (∀ τ i j, (X : K⟦X⟧) ∣ Z 1 τ i j - Z 0 τ i j) → ∃ M β : ℝ, 0 ≤ β ∧ ∀ n τ i j, Z n τ i j ∈ R O K l k ∧ normR l k (Z (n + 1) τ i j - Z n τ i j) ≤ M * β ^ n * rad l k ^ (l ^ n) := by
  intro O K _ _ _ _ _ l a _ _ ι _ _ k hk B c Z hB h0 hrec hX
  have hr : 0 < rad l k := rad_pos l k
  have hr1 : rad l k ≤ 1 := rad_le_one l hk.le
  have hmem : ∀ n τ i j, Z n τ i j ∈ R O K l k := by
    intro n
    induction n with
    | zero =>
      intro τ i j
      rw [h0, Matrix.map_apply]
      exact HasK.C_mem _
    | succ n ih =>
      intro τ i j
      rw [hrec, Matrix.mul_apply]
      refine Subalgebra.sum_mem _ fun q _ => mul_mem ?_ (by rw [Matrix.map_apply]; exact HasK.C_mem _)
      rw [Matrix.mul_apply]
      exact Subalgebra.sum_mem _ fun p _ => mul_mem (hB _ _ _)
        (by rw [Matrix.map_apply]; exact frob_mem_R l hk.le (ih _ _ _))
  have hnn : ∀ f ∈ R O K l k, 0 ≤ normR l k f := fun f hf =>
    (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le 0)).trans (le_normR hf 0)
  let D : ℕ → ZMod a → Matrix ι ι K⟦X⟧ := fun n τ => Z (n + 1) τ - Z n τ
  have hD : ∀ n τ i j, D (n + 1) τ i j =
      ∑ q, (∑ p, B τ i p * frob K l (D n (τ - 1) p q)) * C (c τ q j) := by
    intro n τ i j
    simp only [D, Matrix.sub_apply]
    rw [hrec (n + 1) τ, hrec n τ]
    simp only [Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub,
      map_sub, Matrix.sub_apply]
  obtain ⟨β, hβ0, hBbd⟩ : ∃ β : ℝ, 0 ≤ β ∧ ∀ τ i j, CoeffBd (rad l k) β (B τ i j) :=
    ⟨∑ x : ZMod a × ι × ι, normR l k (B x.1 x.2.1 x.2.2),
      Finset.sum_nonneg fun x _ => hnn _ (hB _ _ _), fun τ i j m =>
      (le_normR (hB τ i j) m).trans (Finset.single_le_sum
        (f := fun x : ZMod a × ι × ι => normR l k (B x.1 x.2.1 x.2.2))
        (fun x _ => hnn _ (hB _ _ _)) (Finset.mem_univ (τ, i, j)))⟩
  obtain ⟨γ, hγ0, hcbd⟩ : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ τ i j, ‖c τ i j‖ ≤ γ :=
    ⟨∑ x : ZMod a × ι × ι, ‖c x.1 x.2.1 x.2.2‖, Finset.sum_nonneg fun x _ => norm_nonneg _,
      fun τ i j => Finset.single_le_sum (f := fun x : ZMod a × ι × ι => ‖c x.1 x.2.1 x.2.2‖)
        (fun x _ => norm_nonneg _) (Finset.mem_univ (τ, i, j))⟩
  have hD0mem : ∀ τ i j, D 0 τ i j ∈ R O K l k := fun τ i j =>
    sub_mem (hmem 1 τ i j) (hmem 0 τ i j)
  obtain ⟨N, hN0, hNbd⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ τ i j, CoeffBd (rad l k) N (D 0 τ i j) :=
    ⟨∑ x : ZMod a × ι × ι, normR l k (D 0 x.1 x.2.1 x.2.2),
      Finset.sum_nonneg fun x _ => hnn _ (hD0mem _ _ _), fun τ i j m =>
      (le_normR (hD0mem τ i j) m).trans (Finset.single_le_sum
        (f := fun x : ZMod a × ι × ι => normR l k (D 0 x.1 x.2.1 x.2.2))
        (fun x _ => hnn _ (hD0mem _ _ _)) (Finset.mem_univ (τ, i, j)))⟩
  have key : ∀ n, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rad l k → ∀ τ i j,
      CoeffBd ρ (N / rad l k * (β * γ) ^ n * ρ ^ (l ^ n)) (D n τ i j) := by
    intro n
    induction n with
    | zero =>
      intro ρ hρ hρr τ i j
      simp only [pow_zero, mul_one, pow_one]
      refine bd_of_coeff_zero hr hρ hρr (hNbd τ i j) ?_
      rw [coeff_zero_eq_constantCoeff_apply]
      exact X_dvd_iff.1 (hX τ i j)
    | succ n ih =>
      intro ρ hρ hρr τ i j
      rw [hD]
      have hρl : ρ ^ l ≤ rad l k :=
        (pow_le_of_le_one hρ (hρr.trans hr1) (Fact.out : l.Prime).ne_zero).trans hρr
      have hM0 : 0 ≤ N / rad l k * (β * γ) ^ n * (ρ ^ l) ^ (l ^ n) :=
        mul_nonneg (mul_nonneg (div_nonneg hN0 hr.le) (pow_nonneg (mul_nonneg hβ0 hγ0) _))
          (pow_nonneg (pow_nonneg hρ _) _)
      have bnd : N / rad l k * (β * γ) ^ (n + 1) * ρ ^ (l ^ (n + 1)) =
          (β * (N / rad l k * (β * γ) ^ n * (ρ ^ l) ^ (l ^ n))) * γ := by
        rw [← pow_mul, ← pow_succ']
        ring
      rw [bnd]
      refine bd_sum _ _ hρ (mul_nonneg (mul_nonneg hβ0 hM0) hγ0) fun q _ =>
        bd_mul hρ (mul_nonneg hβ0 hM0) hγ0 ?_ (bd_le (hcbd τ q j) (bd_C (c τ q j)))
      exact bd_sum _ _ hρ (mul_nonneg hβ0 hM0) fun p _ =>
        bd_mul hρ hβ0 hM0 (bd_mono hρ hρr (hBbd τ i p))
          (bd_frob l hM0 (ih (ρ ^ l) (pow_nonneg hρ _) hρl (τ - 1) p q))
  refine ⟨N / rad l k, β * γ, mul_nonneg hβ0 hγ0, fun n τ i j => ⟨hmem n τ i j, ?_⟩⟩
  exact ciSup_le fun m => key n (rad l k) hr.le le_rfl τ i j m
end GlobalTheory.BK
