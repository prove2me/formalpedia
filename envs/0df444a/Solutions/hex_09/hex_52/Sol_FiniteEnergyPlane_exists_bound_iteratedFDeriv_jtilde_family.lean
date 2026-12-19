-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_jtilde_family
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:29:59.503246+00:00
-- url     : https://prove2.me/submissions/fd8d1a67-d50f-4e99-901c-2e24a9335958

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_45.hex_c0.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_c9.hex_e6.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem secF_seq {Λ : Type} [NormedAddCommGroup Λ] (p₀ : Λ) (p : ℕ → Λ)
    (hp : ∀ n : ℕ, ‖p n - p₀‖ < 1 / ((n : ℝ) + 1)) : Tendsto p atTop (𝓝 p₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem exists_bound_iteratedFDeriv_jtilde_family_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K₀ : Set (V n)) (hK₀ : IsCompact K₀) (hK₀0 : (0 : V n) ∉ K₀) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ v : ℂ → V n,
      ContDiffOn ℝ 1 v (ball 0 1) → JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) v →
      MapsTo v (ball 0 1) K₀ → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ≤ C) →
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k v 0‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  choose p hpδ hp v hv hhol hmaps hC k hk hlt using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) (by positivity) (n : ℝ)
  have hK₀O : K₀ ⊆ {y : V n | y ≠ 0} := fun y hy h => hK₀0 (h ▸ hy)
  obtain ⟨φ, hφ, w, hw, -, -, hlim⟩ := JHolomorphic.exists_subseq_tendstoCInftyLocOn
    (Jtilde H (J p₀)) (fun i => Jtilde H (J (p i))) _ K₀ (jtilde_isAlmostComplexOn H hH _ (hcomp p₀ hp₀)).1
    (fun i => (jtilde_isAlmostComplexOn H hH _ (hcomp _ (hpδ i))).1)
    (tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ (hcomp p₀ hp₀) p (secF_seq p₀ p hp))
    hK₀ hK₀O v hv hhol hmaps C hC
  have h1 : ∀ᶠ i in atTop, ∀ j ∈ Finset.range (m + 1),
      dist (iteratedFDeriv ℝ j w 0) (iteratedFDeriv ℝ j (v (φ i)) 0) < 1 := by
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim {0} (by simp) isCompact_singleton j) 1
      one_pos] with i hi using hi 0 rfl
  set B : ℝ := ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j w 0‖ with hB
  obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
  obtain ⟨i, hi, hiN⟩ := (h1.and (eventually_ge_atTop N)).exists
  have hkm : k (φ i) ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hk _))
  have h2 := hi _ hkm
  have h3 : ‖iteratedFDeriv ℝ (k (φ i)) w 0‖ ≤ B :=
    Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j w 0‖) (fun _ _ => norm_nonneg _) hkm
  have h4 := hlt (φ i)
  have h5 : (N : ℝ) ≤ (φ i : ℝ) := by exact_mod_cast hiN.trans (hφ.id_le i)
  rw [dist_comm, dist_eq_norm] at h2
  have h6 := norm_sub_norm_le (iteratedFDeriv ℝ (k (φ i)) (v (φ i)) 0)
    (iteratedFDeriv ℝ (k (φ i)) w 0)
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V n → V n →L[ℝ] V n) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K₀ : Set (V n)) (hK₀ : IsCompact K₀) (hK₀0 : (0 : V n) ∉ K₀) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ v : ℂ → V n,
      ContDiffOn ℝ 1 v (ball 0 1) → JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) v →
      MapsTo v (ball 0 1) K₀ → (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ≤ C) →
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k v 0‖ ≤ M :=
  exists_bound_iteratedFDeriv_jtilde_family_aux H hH J δ hcomp hsmooth p₀ hp₀ K₀ hK₀ hK₀0 C m
