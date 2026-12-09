-- Prove2me | solution 1 for FiniteEnergyPlane.surjective_of_apply_diskJet2_eq_linearization
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-09T20:56:25.036828+00:00
-- url     : https://prove2.me/submissions/8afedef5-3d1c-411f-9db2-e52e915fc952

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib
import Theorems.hex_fe.hex_a2.Thm_FiniteEnergyPlane_diskJet2_add_smul
import Theorems.hex_41.hex_ab.Thm_FiniteEnergyPlane_diskJet1_add_smul
import Theorems.hex_4e.hex_82.Thm_FiniteEnergyPlane_diskJet1_congr_of_eqOn
import Theorems.hex_6e.hex_83.Thm_FiniteEnergyPlane_norm_diskJet2_sobolevNorm
import Theorems.hex_af.hex_26.Thm_FiniteEnergyPlane_norm_diskJet1_sobolevNorm
import Theorems.hex_8a.hex_ea.Thm_FiniteEnergyPlane_surjective_of_bounded_preimage_of_dense
import Theorems.hex_ec.hex_d9.Thm_FiniteEnergyPlane_finiteDimensional_ker_of_approx
import Theorems.hex_74.hex_e0.Thm_FiniteEnergyPlane_exists_linearization_rightInverse_sobolevNorm_le
import Theorems.hex_19.hex_63.Thm_FiniteEnergyPlane_exists_subseq_tendsto_linearization_kernel
import Theorems.hex_9b.hex_82.Thm_JHolomorphic_exists_contDiffOn_eq_deriv_dbarJ_add_smul
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem dl_span_subset {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M) (h0 : (0 : M) ∈ s)
    (hlin : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, a • x + b • y ∈ s) :
    (Submodule.span ℝ s : Set M) ⊆ s := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact h0
  | add x y _ _ hx hy => simpa using hlin x hx y hy 1 1
  | smul a x _ hx => simpa using hlin x hx 0 h0 a 0

/-- Onto, phrased through a parametrisation `j1` of a dense subspace. -/
theorem dl_surjective_of_jet {E F α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Submodule ℝ E)
    (hX : IsClosed (X : Set E)) (Y : Submodule ℝ F) (T : X →L[ℝ] Y)
    (j2 : α → E) (S : Set α) (hA : ∀ ξ ∈ S, j2 ξ ∈ X) (j1 : β → F) (G : Set β)
    (hspan : (Submodule.span ℝ (j1 '' G) : Set F) ⊆ j1 '' G)
    (hDY : Submodule.span ℝ (j1 '' G) ≤ Y)
    (hYD : (Y : Set F) ⊆ closure (Submodule.span ℝ (j1 '' G) : Set F)) (C : ℝ)
    (hC : ∀ g ∈ G, ∃ ξ, ∃ hξ : ξ ∈ S, (T ⟨j2 ξ, hA ξ hξ⟩ : F) = j1 g ∧ ‖j2 ξ‖ ≤ C * ‖j1 g‖) :
    Function.Surjective T := by
  refine surjective_of_bounded_preimage_of_dense X hX Y T _ hDY hYD C fun y hy => ?_
  obtain ⟨g, hg, rfl⟩ := hspan hy
  obtain ⟨ξ, hξ, h1, h2⟩ := hC g hg
  exact ⟨j2 ξ, hA ξ hξ, h1, h2⟩

/-- Finite-dimensional kernel, phrased through a parametrisation `j2` of a dense subset. -/
theorem dl_finiteDimensional_ker_of_jet {E F α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (X : Submodule ℝ E)
    (Y : Submodule ℝ F) (T : X →L[ℝ] Y) (j2 : α → E) (S : Set α) (hA : ∀ ξ ∈ S, j2 ξ ∈ X)
    (hXA : (X : Set E) ⊆ closure (j2 '' S))
    (hcomp : ∀ ξ : ℕ → α, ∀ hξ : ∀ n, ξ n ∈ S, (∀ n, ‖j2 (ξ n)‖ ≤ 2) →
      Tendsto (fun n => ‖(T ⟨j2 (ξ n), hA _ (hξ n)⟩ : F)‖) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ, ∃ hκ : κ ∈ S, (T ⟨j2 κ, hA κ hκ⟩ : F) = 0 ∧
        Tendsto (fun n => ‖j2 (ξ (φ n)) - j2 κ‖) atTop (𝓝 0)) :
    FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] Y)) := by
  have hA' : j2 '' S ⊆ X := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hA ξ hξ
  refine finiteDimensional_ker_of_approx X Y T (j2 '' S) hA' hXA fun a ha hab hT0 => ?_
  have ha2 := ha
  choose ξ hξS hξa using ha2
  have e : a = fun n => j2 (ξ n) := funext fun n => (hξa n).symm
  subst e
  obtain ⟨φ, hφ, κ, hκ, hTκ, hlim⟩ := hcomp ξ hξS hab hT0
  exact ⟨φ, hφ, j2 κ, ⟨κ, hκ, rfl⟩, hTκ, hlim⟩

theorem dl_diskJet2_sub (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) :
    diskJet2 (f - g) = diskJet2 f - diskJet2 g := by
  have h := diskJet2_add_smul f g hf hg 1 (-1)
  have e : (1 : ℝ) • f + (-1 : ℝ) • g = f - g := by funext z; simp [sub_eq_add_neg]
  rw [e] at h
  rw [h, one_smul, neg_one_smul, sub_eq_add_neg]

theorem dl_zero_mem (e : ℂ → V 1) (c₀ : ℝ → ℂ) : (0 : ℂ → V 1) ∈ diskTangentSections e c₀ :=
  ⟨contDiffOn_const, fun t => ⟨0, by simp⟩⟩

theorem dl_lin_mem (e : ℂ → V 1) (c₀ : ℝ → ℂ) (ξ η : ℂ → V 1)
    (hξ : ξ ∈ diskTangentSections e c₀) (hη : η ∈ diskTangentSections e c₀) (a b : ℝ) :
    a • ξ + b • η ∈ diskTangentSections e c₀ := by
  refine ⟨(hξ.1.const_smul a).add (hη.1.const_smul b), fun t => ?_⟩
  obtain ⟨v, hv⟩ := hξ.2 t
  obtain ⟨w, hw⟩ := hη.2 t
  refine ⟨a • v + b • w, ?_⟩
  simp only [map_add, map_smul, hv, hw, Pi.add_apply, Pi.smul_apply]

theorem dl_mem2 {e : ℂ → V 1} {c₀ : ℝ → ℂ} {ξ : ℂ → V 1} (hξ : ξ ∈ diskTangentSections e c₀) :
    diskJet2 ξ ∈ diskW2p e c₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξ, rfl⟩)

theorem dl_jet20 : diskJet2 (0 : ℂ → V 1) = 0 := by
  simpa using diskJet2_add_smul 0 0 contDiffOn_const contDiffOn_const 0 0

theorem dl_jet10 : diskJet1 (0 : ℂ → V 1) = 0 := by
  simpa using diskJet1_add_smul 0 0 contDiffOn_const contDiffOn_const 0 0

theorem dl_D2 (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    (Submodule.span ℝ (diskJet2 '' diskTangentSections e c₀) : Set DiskJet2) ⊆
      diskJet2 '' diskTangentSections e c₀ := by
  apply dl_span_subset
  · exact ⟨0, dl_zero_mem e c₀, dl_jet20⟩
  · rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ a b
    exact ⟨a • ξ + b • η, dl_lin_mem e c₀ ξ η hξ hη a b, diskJet2_add_smul ξ η hξ.1 hη.1 a b⟩

theorem dl_D1 :
    (Submodule.span ℝ (diskJet1 '' {g : ℂ → V 1 | ContDiffOn ℝ ∞ g (closedBall 0 1)}) :
      Set DiskJet1) ⊆ diskJet1 '' {g : ℂ → V 1 | ContDiffOn ℝ ∞ g (closedBall 0 1)} := by
  apply dl_span_subset
  · exact ⟨0, contDiffOn_const, dl_jet10⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b
    exact ⟨a • f + b • g, (hf.const_smul a).add (hg.const_smul b),
      diskJet1_add_smul f g hf hg a b⟩

/-- The linearized operator `ξ ↦ d/dτ|₀ ∂̄_J̃ (u₀ + τ ξ)`. -/
noncomputable def dlLin (H : V 1 → ℝ) (J₀ : V 1 → V 1 →L[ℝ] V 1) (u₀ : ℂ → V 1) (ξ : ℂ → V 1) (z : ℂ) : V 1 :=
  deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0

theorem dl_rep (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (e : ℂ → V 1) (z₀ : ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (ξ : ℂ → V 1)
    (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1)) :
    ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, dlLin H J₀ u₀ ξ z = g z := by
  obtain ⟨⟨-, hu, hu0, -, -, -⟩, -⟩ := hu₀
  simp only [Finset.coe_empty, Set.diff_empty] at hu hu0
  have hJ := (jtilde_isAlmostComplexOn H hH J₀ hJ₀).1
  obtain ⟨g, hg, hgL⟩ := JHolomorphic.exists_contDiffOn_eq_deriv_dbarJ_add_smul (Jtilde H J₀)
    {y | y ≠ 0} hJ.1 hJ.2.1 u₀ ξ hu hu0 hξ
  exact ⟨g, hg, fun z hz => (hgL z hz).symm⟩

/-- The right-inverse bound in jet norms. -/
theorem dl_R_real (e : ℂ → V 1) (c₀ : ℝ → ℂ) (L : (ℂ → V 1) → ℂ → V 1) (C : ℝ≥0)
    (hC : ∀ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) →
      ∃ ξ ∈ diskTangentSections e c₀, (∀ z ∈ ball (0 : ℂ) 1, L ξ z = g z) ∧
        DbarRegularity.sobolevNorm 2 4 (ball 0 1) ξ ≤
          C * DbarRegularity.sobolevNorm 1 4 (ball 0 1) g)
    (g : ℂ → V 1) (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) :
    ∃ ξ ∈ diskTangentSections e c₀, (∀ z ∈ ball (0 : ℂ) 1, L ξ z = g z) ∧
      ‖diskJet2 ξ‖ ≤ 2 * C * ‖diskJet1 g‖ := by
  obtain ⟨ξ, hξ, hξL, hξC⟩ := hC g hg
  refine ⟨ξ, hξ, hξL, ?_⟩
  have h1 := (norm_diskJet2_sobolevNorm ξ hξ.1).1
  have h2 := (norm_diskJet1_sobolevNorm g hg).2
  have key : ENNReal.ofReal ‖diskJet2 ξ‖ ≤ ENNReal.ofReal (2 * C * ‖diskJet1 g‖) := by
    calc ENNReal.ofReal ‖diskJet2 ξ‖ ≤ DbarRegularity.sobolevNorm 2 4 (ball 0 1) ξ := h1
      _ ≤ C * DbarRegularity.sobolevNorm 1 4 (ball 0 1) g := hξC
      _ ≤ C * (2 * ENNReal.ofReal ‖diskJet1 g‖) := by gcongr
      _ = ENNReal.ofReal (2 * C * ‖diskJet1 g‖) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
          ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- Kernel compactness in jet norms. -/
theorem dl_KR_real (e : ℂ → V 1) (c₀ : ℝ → ℂ) (L : (ℂ → V 1) → ℂ → V 1)
    (hrep : ∀ ξ ∈ diskTangentSections e c₀, ∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, L ξ z = g z)
    (hKR : ∀ (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0), (∀ n, ξ n ∈ diskTangentSections e c₀) →
      (∀ n, DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ n) ≤ B) →
      (∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1)) →
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, L (ξ n) z = g n z) →
      Tendsto (fun n => DbarRegularity.sobolevNorm 1 4 (ball 0 1) (g n)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ ∈ diskTangentSections e c₀,
        (∀ z ∈ ball (0 : ℂ) 1, L κ z = 0) ∧
        Tendsto (fun n => DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ (φ n) - κ)) atTop (𝓝 0))
    (ξ : ℕ → ℂ → V 1) (hξS : ∀ n, ξ n ∈ diskTangentSections e c₀)
    (hB : ∀ n, ‖diskJet2 (ξ n)‖ ≤ 2)
    (h0 : Tendsto (fun n => ‖diskJet1 (L (ξ n))‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ ∈ diskTangentSections e c₀,
      (∀ z ∈ ball (0 : ℂ) 1, L κ z = 0) ∧
      Tendsto (fun n => ‖diskJet2 (ξ (φ n)) - diskJet2 κ‖) atTop (𝓝 0) := by
  choose g hg hgL using fun n => hrep (ξ n) (hξS n)
  have hjg : ∀ n, diskJet1 (L (ξ n)) = diskJet1 (g n) := fun n => diskJet1_congr_of_eqOn _ _ (hgL n)
  have hN1 : Tendsto (fun n => DbarRegularity.sobolevNorm 1 4 (ball 0 1) (g n)) atTop (𝓝 0) := by
    have hb : ∀ n : ℕ, DbarRegularity.sobolevNorm 1 4 (ball 0 1) (g n) ≤
        2 * ENNReal.ofReal ‖diskJet1 (L (ξ n))‖ := fun n => by
      rw [hjg n]; exact (norm_diskJet1_sobolevNorm (g n) (hg n)).2
    have ht : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ‖diskJet1 (L (ξ n))‖) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h0)
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      simpa using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb
  have hξB : ∀ n, DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ n) ≤ ((6 : ℝ≥0) : ℝ≥0∞) := by
    intro n
    calc DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ n)
        ≤ 3 * ENNReal.ofReal ‖diskJet2 (ξ n)‖ := (norm_diskJet2_sobolevNorm _ (hξS n).1).2
      _ ≤ 3 * ENNReal.ofReal 2 := by gcongr; exact hB n
      _ = ((6 : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.ofReal_ofNat]; norm_num
  obtain ⟨φ, hφ, κ, hκS, hκL, hκt⟩ := hKR ξ g 6 hξS hξB hg hgL hN1
  refine ⟨φ, hφ, κ, hκS, hκL, ?_⟩
  have hle : ∀ n, ENNReal.ofReal ‖diskJet2 (ξ (φ n)) - diskJet2 κ‖ ≤
      DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ (φ n) - κ) := fun n => by
    rw [← dl_diskJet2_sub _ _ (hξS (φ n)).1 hκS.1]
    exact (norm_diskJet2_sobolevNorm _ ((hξS (φ n)).1.sub hκS.1)).1
  have h1 : Tendsto (fun n => ENNReal.ofReal ‖diskJet2 (ξ (φ n)) - diskJet2 κ‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hκt (fun _ => zero_le) hle
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  rw [ENNReal.toReal_zero] at h2
  exact h2.congr fun n => ENNReal.toReal_ofReal (norm_nonneg _)

set_option maxHeartbeats 1000000 in
theorem surjective_of_apply_diskJet2_eq_linearization_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (T : diskW2p e c₀ →L[ℝ] diskW1p)
    (hT : ∀ (η : ℂ → V 1) (_ : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀),
      (T ⟨_, hmem⟩ : DiskJet1) =
        diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0) :
    Function.Surjective T ∧
      FiniteDimensional ℝ (LinearMap.ker (T : diskW2p e c₀ →ₗ[ℝ] diskW1p)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_linearization_rightInverse_sobolevNorm_le H hH e ρ he z₀ hz₀ J₀
      hJ₀ u₀ hu₀ c₀ hc₀ honto 4 (by norm_num) (by norm_num)
    have hC' : ∀ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) →
        ∃ ξ ∈ diskTangentSections e c₀, (∀ z ∈ ball (0 : ℂ) 1, dlLin H J₀ u₀ ξ z = g z) ∧
          DbarRegularity.sobolevNorm 2 4 (ball 0 1) ξ ≤
            C * DbarRegularity.sobolevNorm 1 4 (ball 0 1) g := by
      intro g hg
      obtain ⟨ξ, hξs, hξb, hξL, hξC⟩ := hC g hg
      exact ⟨ξ, ⟨hξs, hξb⟩, hξL, hξC⟩
    have hXc : IsClosed (diskW2p e c₀ : Set DiskJet2) := Submodule.isClosed_topologicalClosure _
    have hDY : Submodule.span ℝ (diskJet1 '' {g : ℂ → V 1 | ContDiffOn ℝ ∞ g (closedBall 0 1)}) ≤
        diskW1p := Submodule.le_topologicalClosure _
    have hYD : (diskW1p : Set DiskJet1) ⊆ closure (Submodule.span ℝ
        (diskJet1 '' {g : ℂ → V 1 | ContDiffOn ℝ ∞ g (closedBall 0 1)}) : Set DiskJet1) :=
      fun y hy => hy
    refine dl_surjective_of_jet (diskW2p e c₀) hXc diskW1p T diskJet2 (diskTangentSections e c₀)
      (fun ξ hξ => dl_mem2 hξ) diskJet1 {g : ℂ → V 1 | ContDiffOn ℝ ∞ g (closedBall 0 1)}
      dl_D1 hDY hYD (2 * C) fun g hg => ?_
    obtain ⟨ξ, hξ, hξL, hξn⟩ := dl_R_real e c₀ (dlLin H J₀ u₀) C hC' g hg
    exact ⟨ξ, hξ, (hT ξ hξ (dl_mem2 hξ)).trans (diskJet1_congr_of_eqOn (dlLin H J₀ u₀ ξ) g hξL), hξn⟩
  · have hrep : ∀ ξ ∈ diskTangentSections e c₀, ∃ g : ℂ → V 1,
        ContDiffOn ℝ ∞ g (closedBall 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, dlLin H J₀ u₀ ξ z = g z :=
      fun ξ hξ => dl_rep H hH J₀ hJ₀ e z₀ u₀ hu₀ ξ hξ.1
    have hKR : ∀ (ξ g : ℕ → ℂ → V 1) (B : ℝ≥0), (∀ n, ξ n ∈ diskTangentSections e c₀) →
        (∀ n, DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ n) ≤ B) →
        (∀ n, ContDiffOn ℝ ∞ (g n) (closedBall 0 1)) →
        (∀ n, ∀ z ∈ ball (0 : ℂ) 1, dlLin H J₀ u₀ (ξ n) z = g n z) →
        Tendsto (fun n => DbarRegularity.sobolevNorm 1 4 (ball 0 1) (g n)) atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ ∈ diskTangentSections e c₀,
          (∀ z ∈ ball (0 : ℂ) 1, dlLin H J₀ u₀ κ z = 0) ∧
          Tendsto (fun n => DbarRegularity.sobolevNorm 2 4 (ball 0 1) (ξ (φ n) - κ)) atTop
            (𝓝 0) := by
      intro ξ g B hξS hξB hg hgL hN1
      obtain ⟨φ, hφ, κ, hκs, hκb, hκL, hκt⟩ := exists_subseq_tendsto_linearization_kernel H hH e
        ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ 4 (by norm_num) (by norm_num) ξ g B
        (fun n => (hξS n).1) (fun n => (hξS n).2) hξB hg hgL hN1
      exact ⟨φ, hφ, κ, ⟨hκs, hκb⟩, hκL, hκt⟩
    have hXA : (diskW2p e c₀ : Set DiskJet2) ⊆ closure (diskJet2 '' diskTangentSections e c₀) :=
      fun v hv => closure_mono (dl_D2 e c₀) hv
    refine dl_finiteDimensional_ker_of_jet (diskW2p e c₀) diskW1p T diskJet2
      (diskTangentSections e c₀) (fun ξ hξ => dl_mem2 hξ) hXA fun ξ hξS hB hT0 => ?_
    have hTa : ∀ n, (T ⟨diskJet2 (ξ n), dl_mem2 (hξS n)⟩ : DiskJet1) =
        diskJet1 (dlLin H J₀ u₀ (ξ n)) := fun n => hT _ (hξS n) _
    obtain ⟨φ, hφ, κ, hκS, hκL, hκt⟩ := dl_KR_real e c₀ (dlLin H J₀ u₀) hrep hKR ξ hξS hB
      (hT0.congr fun n => by rw [hTa n])
    exact ⟨φ, hφ, κ, hκS,
      (hT κ hκS (dl_mem2 hκS)).trans ((diskJet1_congr_of_eqOn (dlLin H J₀ u₀ κ) 0 hκL).trans dl_jet10),
      hκt⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (T : diskW2p e c₀ →L[ℝ] diskW1p)
    (hT : ∀ (η : ℂ → V 1) (_ : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀),
      (T ⟨_, hmem⟩ : DiskJet1) =
        diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0) :
    Function.Surjective T ∧
      FiniteDimensional ℝ (LinearMap.ker (T : diskW2p e c₀ →ₗ[ℝ] diskW1p)) :=
  surjective_of_apply_diskJet2_eq_linearization_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto T hT
