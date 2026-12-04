-- Prove2me | solution 1 for StationaryBwK.optFD_attained
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:52:32.984707+00:00
-- url     : https://prove2.me/submissions/c64db422-8d28-41cf-9aa0-22e3cadfcfdf

import Mathlib
import Definitions.hex_f0.hex_41.Def_StationaryBwK_Benchmark

open StationaryBwK

theorem solution {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (r : ℕ → Fin K → ℝ) (c : ℕ → Fin d → Fin K → ℝ)
    (hc₀ : ∀ t ∈ Finset.Icc 1 T, ∀ i, c t i a₀ = 0) :
    ∃ (Ts : ℕ) (p : Fin K → ℝ), IsOptFDSolution T B r c Ts p ∧ fdValue r Ts p = optFD T B r c := by
  have hcontE : ∀ (f : ℕ → Fin K → ℝ) (n : ℕ),
      Continuous fun p : Fin K → ℝ => ∑ t ∈ Finset.Icc 1 n, expect p (f t) := by
    intro f n
    unfold expect
    exact continuous_finset_sum _ fun t _ =>
      continuous_finset_sum _ fun a _ => (continuous_apply a).mul continuous_const
  have key : ∀ Ts ∈ Finset.Icc 1 T, ∃ p : Fin K → ℝ,
      (p ∈ stdSimplex ℝ (Fin K) ∧ FDFeasible B c Ts p) ∧
        ∀ p', (p' ∈ stdSimplex ℝ (Fin K) ∧ FDFeasible B c Ts p') →
          fdValue r Ts p' ≤ fdValue r Ts p := by
    intro Ts hTs
    obtain ⟨F, hF⟩ : ∃ F : Set (Fin K → ℝ),
        F = {p | p ∈ stdSimplex ℝ (Fin K) ∧ FDFeasible B c Ts p} := ⟨_, rfl⟩
    have hFeq : F = stdSimplex ℝ (Fin K) ∩
        ⋂ i : Fin d, {p | ∑ t ∈ Finset.Icc 1 Ts, expect p (fun a => c t i a) ≤ B} := by
      rw [hF]
      ext p
      simp [FDFeasible]
    have hclosed : IsClosed F := by
      rw [hFeq]
      exact (isCompact_stdSimplex ℝ (Fin K)).isClosed.inter
        (isClosed_iInter fun i =>
          isClosed_le (hcontE (fun t a => c t i a) Ts) continuous_const)
    have hcomp : IsCompact F :=
      (isCompact_stdSimplex ℝ (Fin K)).of_isClosed_subset hclosed
        (by rw [hFeq]; exact Set.inter_subset_left)
    have hne : F.Nonempty := by
      refine ⟨Pi.single a₀ 1, ?_⟩
      rw [hF]
      refine ⟨single_mem_stdSimplex ℝ a₀, fun i => ?_⟩
      have h0 : ∀ t ∈ Finset.Icc 1 Ts,
          expect (Pi.single a₀ (1 : ℝ)) (fun a => c t i a) = 0 := by
        intro t ht
        have htT : t ∈ Finset.Icc 1 T := by
          have h1 := Finset.mem_Icc.mp ht
          have h2 := Finset.mem_Icc.mp hTs
          exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
        unfold expect
        rw [Finset.sum_eq_single a₀]
        · simp [hc₀ t htT i]
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · simp
      rw [Finset.sum_eq_zero h0]
      exact hB.le
    have hcont : ContinuousOn (fun p => fdValue r Ts p) F := by
      unfold fdValue
      exact (hcontE r Ts).continuousOn
    obtain ⟨p, hpF, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    refine ⟨p, by rw [hF] at hpF; exact hpF, fun p' hp' => ?_⟩
    exact isMaxOn_iff.mp hmax p' (by rw [hF]; exact hp')
  choose! P hP using key
  obtain ⟨Ts, hTs, hTsmax⟩ := Finset.exists_max_image (Finset.Icc 1 T)
    (fun Ts => fdValue r Ts (P Ts)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hopt : IsOptFDSolution T B r c Ts (P Ts) :=
    ⟨hTs, (hP Ts hTs).1.1, (hP Ts hTs).1.2, fun Ts' hTs' p' hp' hf' =>
      le_trans ((hP Ts' hTs').2 p' ⟨hp', hf'⟩) (hTsmax Ts' hTs')⟩
  refine ⟨Ts, P Ts, hopt, ?_⟩
  unfold optFD
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨Ts, hTs, P Ts, hopt.2.1, hopt.2.2.1, rfl⟩, ?_⟩
  rintro v ⟨Ts', hTs', p', hp', hf', rfl⟩
  exact hopt.2.2.2 Ts' hTs' p' hp' hf'
