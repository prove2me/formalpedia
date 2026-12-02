-- Prove2me | solution 1 for UnknownLoads.Coxian.proposition_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:26:52.220691+00:00
-- url     : https://prove2.me/submissions/0dff820d-693c-4938-8e2d-d7934fd380ba

import Mathlib
import Definitions.hex_bf.hex_6e.Def_UnknownLoads_Coxian_NicePaths
import Theorems.hex_d5.hex_9b.Thm_UnknownLoads_Coxian_proposition_14
import Theorems.hex_8f.hex_f8.Thm_UnknownLoads_Coxian_lemma_15
import Theorems.hex_9a.hex_a3.Thm_UnknownLoads_Coxian_poisson_fslln

open MeasureTheory Filter Topology
open UnknownLoads.Coxian

theorem solution {P : Params} {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (sys : System P Ω μP) (T : ℝ) (hT : 0 < T) :
    ∃ BT : ℕ, 0 < BT ∧ ∀ᵐ ω ∂μP, IsNicePath sys T BT ω := by
  obtain ⟨BT, hBT, h15⟩ := lemma_15 sys T hT
  refine ⟨BT, hBT, ?_⟩
  have h14 := proposition_14 sys T hT
  have harr := poisson_fslln (sys.N (0, 0, 0))
  have hall : ∀ᵐ ω ∂μP, ∀ x : Profile P.r × Fin P.r × Fin 2, ∀ T' : ℝ,
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) =>
        ((sys.N (x.1, x.2.1.succ, x.2.2)).count ((n : ℝ) * t) ω : ℝ) / n) (fun t => t) atTop
        (Set.Icc 0 T') := by
    rw [ae_all_iff]
    intro x
    exact poisson_fslln (sys.N (x.1, x.2.1.succ, x.2.2))
  filter_upwards [sys.solves, h14, h15, sys.s0_tendsto, harr, hall] with ω h0 h14ω h15ω hs0 harrω hallω
  refine ⟨h0, h14ω, ?_, hs0, ?_, ?_⟩
  · obtain ⟨nT, hnT⟩ := eventually_atTop.mp h15ω
    exact ⟨nT, hnT⟩
  · -- (24b): time change t ↦ λ t
    have h := harrω (P.lam * T)
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn t ht
    have ht' : P.lam * t ∈ Set.Icc 0 (P.lam * T) :=
      ⟨mul_nonneg P.lam_nonneg ht.1, mul_le_mul_of_nonneg_left ht.2 P.lam_nonneg⟩
    have := hn (P.lam * t) ht'
    simpa [arrivalCount, mul_assoc] using this
  · intro ν i j
    exact hallω (ν, i, j) _
