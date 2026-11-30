-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_2_whp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:15.189066+00:00
-- url     : https://prove2.me/submissions/bc6ba412-c001-4737-8141-c5d98332ae7e

import Mathlib
import Definitions.hex_62.hex_cd.Def_MetricTSPSublinear_rootedKruskal
import Theorems.hex_49.hex_ca.Thm_MetricTSPSublinear_claim_9_2_prim_order
import Theorems.hex_46.hex_65.Thm_MetricTSPSublinear_sample_hits_large_sets

open MetricTSPSublinear

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (s k : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun u : Fin s → Fin n => ∃ R : Finset (Fin n), R.Nonempty ∧
        Finset.univ.image u ⊆ R ∧ ∃ v, k ≤ (RootedKruskal.primPath d R v).length)).card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) ^ s * Real.exp (-(k : ℝ) * s / n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (Finset.univ.filter (fun u : Fin s → Fin 0 => ∃ R : Finset (Fin 0), R.Nonempty ∧
        Finset.univ.image u ⊆ R ∧ ∃ v, k ≤ (RootedKruskal.primPath d R v).length)) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro _ R hR; obtain ⟨x, _⟩ := hR; exact x.elim0
    rw [this]; simp
  -- the first k Prim vertices from v, run without roots
  set A : Fin n → Finset (Fin n) := fun v => RootedKruskal.vset v (RootedKruskal.primPairs d ∅ v (k - 1))
    with hA
  set J := {v : Fin n // k ≤ (A v).card}
  have hsub : Finset.univ.filter (fun u : Fin s → Fin n => ∃ R : Finset (Fin n), R.Nonempty ∧
        Finset.univ.image u ⊆ R ∧ ∃ v, k ≤ (RootedKruskal.primPath d R v).length) ⊆
      Finset.univ.filter (fun u : Fin s → Fin n => ∃ j : J, ∀ i, u i ∉ A j.1) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨R, hR, huR, v, hv⟩ := hu
    have h := claim_9_2_prim_order d R hR v (k - 1) (by omega)
    have hcard : (A v).card = k := by rw [hA]; simp only; rw [h.2]; omega
    refine ⟨⟨v, hcard.ge⟩, fun i hi => ?_⟩
    have hdis := h.1
    exact Finset.disjoint_left.mp hdis hi (huR (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hcount := sample_hits_large_sets n s k hn (fun j : J => A j.1) (fun j => j.2)
  have hJ : (Fintype.card J : ℝ) ≤ n := by
    have : Fintype.card J ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
    simpa using (Nat.cast_le (α := ℝ)).mpr this
  have h3 : ((Finset.univ.filter (fun u : Fin s → Fin n => ∃ R : Finset (Fin n), R.Nonempty ∧
        Finset.univ.image u ⊆ R ∧ ∃ v, k ≤ (RootedKruskal.primPath d R v).length)).card : ℝ) ≤
      ((Finset.univ.filter (fun u : Fin s → Fin n => ∃ j : J, ∀ i, u i ∉ A j.1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ s * Real.exp (-(k : ℝ) * s / n) := by positivity
  refine h3.trans (le_trans (le_of_eq ?_) (hcount.trans ?_))
  · congr 2
  · exact mul_le_mul_of_nonneg_right hJ hpos
