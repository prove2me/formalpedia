-- Prove2me | solution 1 for ArapostathisAC.CanonicalPolicy.JN_canonical_le
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:53.138655+00:00
-- url     : https://prove2.me/submissions/029eb8f9-410a-4920-9f0f-95486cab0058

import Mathlib
import Definitions.hex_a0.hex_59.Def_ArapostathisAC_CanonicalPolicy_CMP

open MeasureTheory ProbabilityTheory Filter Preorder
open ArapostathisAC.CanonicalPolicy

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

omit [StandardBorelSpace S] [BorelSpace A] in
private lemma initial_prob (M : BorelCMP S A) (π : Policy M) (x : S) :
    IsProbabilityMeasure (initMeasure π x) := by
  unfold initMeasure
  exact Measure.isProbabilityMeasure_map (measurable_const.prodMk measurable_id).aemeasurable

omit [StandardBorelSpace S] [BorelSpace A] in
private lemma pair_admissible (M : BorelCMP S A) (π : Policy M) (x : S) (t : ℕ) :
    ∀ᵐ ω ∂pathMeasure M π x, (ω t).2 ∈ M.U (ω t).1 := by
  have := initial_prob M π x
  unfold pathMeasure
  cases t with
  | zero =>
    -- Restricting the trajectory to time zero recovers the initial law.
    refine ae_of_ae_map (measurable_frestrictLe (X := fun _ : ℕ => S × A) 0).aemeasurable
      (p := fun z => (z default).2 ∈ M.U (z default).1) ?_
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    refine (ae_map_iff ?_ ?_).2 ?_
    · fun_prop
    · exact measurable_pi_apply (X := fun _ : Finset.Iic (0 : ℕ) => S × A) default M.K_meas
    change ∀ᵐ z ∂initMeasure π x, z.2 ∈ M.U z.1
    unfold initMeasure
    refine (ae_map_iff ?_ M.K_meas).2 ?_
    · fun_prop
    exact π.adm 0 (fun j => j.elim0, x)
  | succ t =>
    -- The joint law of the prefix and the next pair uses the policy's next rule.
    refine ae_of_ae_map
      (((measurable_frestrictLe (X := fun _ : ℕ => S × A) t).prodMk
        (measurable_pi_apply (t + 1))).aemeasurable)
      (p := fun z => z.2.2 ∈ M.U z.2.1) ?_
    rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    refine Measure.ae_compProd_of_ae_ae (measurable_snd M.K_meas)
      (Eventually.of_forall fun hist => ?_)
    unfold stepKernel
    refine Kernel.ae_compProd_of_ae_ae M.K_meas (Eventually.of_forall fun y => ?_)
    exact π.adm (t + 1) (histFin t hist, y)

theorem solution (M : BorelCMP S A) (hc : CostBounded M) (ρ h : S → ℝ) (πs : Policy M)
    (hcan : IsCanonical M ρ h πs) (N : ℕ) (x : S) (π : Policy M) :
    JN M πs N h x ≤ JN M π N h x := by
  rw [(hcan.2.2 N x).1]
  unfold JNopt
  apply ciInf_le _ π
  obtain ⟨C, hC⟩ := hc
  obtain ⟨H, hH⟩ := hcan.2.1.2
  refine ⟨-(N * C + H), ?_⟩
  rintro _ ⟨σ, rfl⟩
  have := initial_prob M σ x
  have : IsProbabilityMeasure (pathMeasure M σ x) := by
    unfold pathMeasure
    infer_instance
  suffices hbound : |JN M σ N h x| ≤ N * C + H from (abs_le.mp hbound).1
  rw [← Real.norm_eq_abs, JN]
  apply le_trans (norm_integral_le_of_norm_le_const (C := N * C + H) ?_)
  · simp
  filter_upwards [ae_all_iff.mpr (pair_admissible M σ x)] with ω hω
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simpa using hH (ω N).1))
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ t ∈ Finset.range N, ‖M.c (ω t)‖ ≤ ∑ _t ∈ Finset.range N, C := by
      apply Finset.sum_le_sum
      intro t _
      simpa using hC (ω t).1 (ω t).2 (hω t)
    _ = N * C := by simp
