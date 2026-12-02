-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_ii_ctight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:08:51.575358+00:00
-- url     : https://prove2.me/submissions/71048861-e047-4132-9e82-1733fdd969cd

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_84.hex_b8.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii
import Theorems.hex_86.hex_34.Thm_RankBasedSDI_LoadBalancing_ctight_of_couplingConverges
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_lem44iict
open RankBasedSDI.LoadBalancing

/-- C-tightness transfers along a pathwise domination by a constant multiple. -/
theorem ctight_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m' → ℝ) (c : ℕ) (hc : 0 < c)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤ c * supDist (U n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ c * modulus (U n ω) t δ)
    (hU : IsCTight P U) : IsCTight P Z := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  constructor
  · intro t ht η hη
    obtain ⟨K, hK⟩ := hU.1 t ht η hη
    refine ⟨c * max K 0, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have h1 := (hω t ht 1 one_pos).1
    have hlt' : ENNReal.ofReal (c * max K 0) < supDist (Z n ω) (fun _ _ => 0) t := hlt
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast] at hlt'
    have h2 := lt_of_lt_of_le hlt' h1
    rw [ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    show ENNReal.ofReal K < supDist (U n ω) (fun _ _ => 0) t
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ < _ := h2
  · intro t ht ε hε η hη
    obtain ⟨δ, hδ, hK⟩ := hU.2 t ht (ε / c) (by positivity) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t δ := hlt
    have h1 := (hω t ht δ hδ).2
    have h2 := lt_of_lt_of_le hlt' h1
    have e : ENNReal.ofReal ε = c * ENNReal.ofReal (ε / c) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg c)]
      congr 1
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    rw [e, ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    exact h2


theorem sum_append_le {N : ℕ} (f g : Fin N → ℝ) (h : ℝ → ℝ) (hh : ∀ x, 0 ≤ h x) :
    (∑ i, h (f i) ≤ ∑ j, h (Fin.append f g j)) ∧ (∑ i, h (g i) ≤ ∑ j, h (Fin.append f g j)) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hh _),
    le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hh _)⟩

theorem sum_append_le2 {N : ℕ} (f1 g1 f2 g2 : Fin N → ℝ) :
    (∑ i, |f1 i - f2 i| ≤ ∑ j, |Fin.append f1 g1 j - Fin.append f2 g2 j|) ∧
    (∑ i, |g1 i - g2 i| ≤ ∑ j, |Fin.append f1 g1 j - Fin.append f2 g2 j|) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _),
    le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)⟩

theorem dom_left {N : ℕ} (f g : ℝ → Fin N → ℝ) (t δ : ℝ) :
    supDist f (fun _ _ => 0) t ≤ ((1 : ℕ) : ℝ≥0∞) *
      supDist (fun s => Fin.append (f s) (g s)) (fun _ _ => 0) t ∧
    modulus f t δ ≤ ((1 : ℕ) : ℝ≥0∞) * modulus (fun s => Fin.append (f s) (g s)) t δ := by
  simp only [Nat.cast_one, one_mul]
  constructor
  · unfold supDist
    refine iSup₂_mono fun s _ => ENNReal.ofReal_le_ofReal ?_
    simpa only [sub_zero] using (sum_append_le (f s) (g s) abs abs_nonneg).1
  · unfold modulus
    refine iSup_mono fun u => iSup_mono fun s => iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_
    exact (sum_append_le2 (f u) (g u) (f s) (g s)).1

theorem dom_right {N : ℕ} (f g : ℝ → Fin N → ℝ) (t δ : ℝ) :
    supDist g (fun _ _ => 0) t ≤ ((1 : ℕ) : ℝ≥0∞) *
      supDist (fun s => Fin.append (f s) (g s)) (fun _ _ => 0) t ∧
    modulus g t δ ≤ ((1 : ℕ) : ℝ≥0∞) * modulus (fun s => Fin.append (f s) (g s)) t δ := by
  simp only [Nat.cast_one, one_mul]
  constructor
  · unfold supDist
    refine iSup₂_mono fun s _ => ENNReal.ofReal_le_ofReal ?_
    simpa only [sub_zero] using (sum_append_le (f s) (g s) abs abs_nonneg).2
  · unfold modulus
    refine iSup_mono fun u => iSup_mono fun s => iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_
    exact (sum_append_le2 (f u) (g u) (f s) (g s)).2

theorem psum_mono (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.range a, z j ≤ ∑ j ∈ Finset.range b, z j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => hz _

/-- The potential service count is locally constant to the right. -/
theorem ps_right (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : potentialService z t = (k : ℕ∞)) :
    ∃ u > t, ∀ t' ∈ Set.Ico t u, potentialService z t' = (k : ℕ∞) := by
  have hsk : ∑ j ∈ Finset.range k, z j ≤ t := by
    by_contra hcon
    push Not at hcon
    rcases k with _ | k
    · simp at hcon; linarith
    · have : potentialService z t ≤ (k : ℕ∞) := by
        unfold potentialService
        refine iSup₂_le fun j hj => ?_
        by_contra hjk
        push Not at hjk
        have hjk' : k + 1 ≤ j := by exact_mod_cast Order.add_one_le_of_lt hjk
        linarith [psum_mono z hz hjk']
      rw [hk] at this
      exact absurd this (by norm_cast; omega)
  have hsk1 : t < ∑ j ∈ Finset.range (k + 1), z j := by
    by_contra hcon
    push Not at hcon
    have : ((k + 1 : ℕ) : ℕ∞) ≤ potentialService z t := by
      unfold potentialService
      exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : ∑ i ∈ Finset.range j, z i ≤ t) => (j : ℕ∞))
        (k + 1) hcon le_rfl
    rw [hk] at this
    exact absurd this (by norm_cast; omega)
  refine ⟨_, hsk1, fun t' ht' => le_antisymm ?_ ?_⟩
  · unfold potentialService
    refine iSup₂_le fun j hj => ?_
    by_contra hjk
    push Not at hjk
    have hjk' : k + 1 ≤ j := by exact_mod_cast Order.add_one_le_of_lt hjk
    linarith [psum_mono z hz hjk', ht'.2]
  · unfold potentialService
    exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : ∑ i ∈ Finset.range j, z i ≤ t') => (j : ℕ∞))
      k (hsk.trans ht'.1) le_rfl

/-- Service times are almost surely nonnegative. -/
theorem Z_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ j, 0 ≤ S.Z n i j ω := by
  rw [ae_all_iff]
  intro j
  rcases j with _ | k
  · exact Filter.Eventually.of_forall fun ω => by
      rcases S.initial n i ω with h | h
      · exact h.2.ge
      · exact h.2.le
  · have hlaw := S.Z_law n i k
    have hm : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    have h0 : S.P {ω | S.Z n i (k + 1) ω < 0} = 0 := by
      rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
      have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x < 0} = Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iio]
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact absurd h (not_lt.2 (div_nonneg h' (S.mu_pos n i).le))
        · intro h
          exact div_neg_of_neg_of_pos h (S.mu_pos n i)
      rw [this]
      exact S.Φser_nonneg i
    rw [ae_iff]
    simpa only [not_le] using h0

theorem S_rc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (S.S n i ω) (Set.Ici t) t := by
  filter_upwards [S.service n i, Z_nonneg S n i] with ω hserv hz t ht
  obtain ⟨k, hSk, hpk⟩ := hserv t ht
  obtain ⟨u, hu, hconst⟩ := ps_right (fun j => S.Z n i j ω) hz ht hpk
  have heq : S.S n i ω =ᶠ[𝓝[Set.Ici t] t] fun _ => (k : ℝ) := by
    filter_upwards [Ico_mem_nhdsGE hu] with t' ht'
    obtain ⟨k', hSk', hpk'⟩ := hserv t' (ht.trans ht'.1)
    rw [hconst t' ht', Nat.cast_inj] at hpk'
    rw [hSk', hpk']
  exact (continuousWithinAt_const (b := (k : ℝ))).congr_of_eventuallyEq heq hSk

end Aux_RankBasedSDI_lem44iict

open Aux_RankBasedSDI_lem44iict RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    IsCTight S.P (Ehat S) ∧ IsCTight S.P (Shat S) := by
  obtain ⟨Ω', _, P', W, W', hP, hBM, hconv⟩ := lemma_4_4_ii S H
  have hZ : ∀ n, ∀ᵐ ω ∂S.P, ∀ i : Fin (N + N), ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (fun s => Fin.append (Ehat S n ω s) (Shat S n ω s) i) (Set.Ici t) t := by
    intro n
    have hS : ∀ᵐ ω ∂S.P, ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
        ContinuousWithinAt (S.S n i ω) (Set.Ici t) t := ae_all_iff.2 fun i => S_rc S n i
    filter_upwards [hS] with ω hω i t ht
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, Ehat]
      exact (((S.E_poisson n i).2.2.2.1 ω t ht).sub
        (continuous_const.mul continuous_id).continuousWithinAt).div_const _
    · simp only [Fin.append_right, Shat]
      exact ((hω i t ht).sub (continuous_const.mul continuous_id).continuousWithinAt).div_const _
  have hlim : ∀ᵐ ω ∂P', ∀ i : Fin (N + N), ContinuousOn (fun t => Fin.append
      (fun i => Real.sqrt (H.lam i) * W ω t i)
      (fun i => Real.sqrt (H.mu i) * serviceSD S i * W' ω t i) i) (Set.Ici 0) := by
    refine Filter.Eventually.of_forall fun ω i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := hBM.1 ω (Fin.castAdd N i)
      simp only [Fin.append_left] at this ⊢
      exact continuousOn_const.mul this
    · have := hBM.1 ω (Fin.natAdd N i)
      simp only [Fin.append_right] at this ⊢
      exact continuousOn_const.mul this
  have hct := ctight_of_couplingConverges S.P P' _ _ hZ hlim hconv
  exact ⟨ctight_of_dom S.P _ _ 1 one_pos (fun n => Filter.Eventually.of_forall fun ω t _ δ _ =>
      dom_left (Ehat S n ω) (Shat S n ω) t δ) hct,
    ctight_of_dom S.P _ _ 1 one_pos (fun n => Filter.Eventually.of_forall fun ω t _ δ _ =>
      dom_right (Ehat S n ω) (Shat S n ω) t δ) hct⟩
