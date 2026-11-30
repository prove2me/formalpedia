-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_far_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:18.224959+00:00
-- url     : https://prove2.me/submissions/39ca4b33-c76f-4f79-9e5e-cfbca07da511

import Theorems.hex_27.hex_f7.Thm_MetricTSPSublinear_cutLP_separated_superadd
import Theorems.hex_be.hex_16.Thm_MetricTSPSublinear_cutLP_union_le

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) (hS : S.Nonempty) (δ ρ : ℝ)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, d a b ≤ δ) (hfar : ∀ s ∈ S, ρ ≤ d s v) (hρ : δ ≤ ρ) :
    cutLP d S + (ρ - δ) ≤ cutLP d (insert v S) ∧
      ∀ s ∈ S, cutLP d (insert v S) ≤ cutLP d S + d s v := by
  classical
  have hins : insert v S = S ∪ {v} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  have hsing : cutLP d {v} = 0 := by
    have hp : pairsIn ({v} : Finset (Fin n)) = ∅ := by
      ext e
      simp only [pairsIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro he
      induction e with
      | _ a b =>
        rw [Finset.mk_mem_sym2_iff] at he
        simp only [Finset.mem_singleton] at he
        rw [Sym2.mk_isDiag_iff, he.1, he.2]
    have hset : {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible ({v} : Finset (Fin n)) x ∧
        t = ∑ e ∈ pairsIn {v}, DoublingMST.edgeCost d e * x e} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hp, Finset.sum_empty]
      constructor
      · rintro ⟨x, _, rfl⟩; rfl
      · rintro rfl
        refine ⟨fun _ => 0, ⟨fun _ => le_refl 0, fun A hA hAne hA' => ?_⟩, rfl⟩
        exact absurd ((Finset.Nonempty.subset_singleton_iff hAne).mp hA) hA'
    unfold cutLP
    rw [hset, csInf_singleton]
  have hδ0 : 0 ≤ δ := by
    obtain ⟨a, ha⟩ := hS
    exact le_trans (by rw [(hd.1 a a).2 rfl]) (hdiam a ha a ha)
  constructor
  · have h := cutLP_separated_superadd d hd S {v} (Finset.disjoint_singleton_right.mpr hv) hS
      (Finset.singleton_nonempty v) δ 0 (ρ - δ) (by linarith) hdiam
      (fun a ha b hb => by
        rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; rw [(hd.1 _ _).2 rfl])
      (fun s hs t ht => by rw [Finset.mem_singleton] at ht; subst ht; linarith [hfar s hs])
    rw [hins]; linarith
  · intro s hs
    have h := cutLP_union_le d hd S {v} s v hs (Finset.mem_singleton_self v)
    rw [hins]; linarith
