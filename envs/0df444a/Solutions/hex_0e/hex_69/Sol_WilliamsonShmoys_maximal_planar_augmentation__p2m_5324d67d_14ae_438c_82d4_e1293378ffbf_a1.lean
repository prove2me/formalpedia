-- Prove2me | solution 1 for WilliamsonShmoys.maximal_planar_augmentation__p2m_5324d67d_14ae_438c_82d4_e1293378ffbf_a1
-- status  : ACCEPTED   (disprove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T11:37:57.186491+00:00
-- url     : https://prove2.me/submissions/892cb15f-e788-4332-a694-64994c553d30

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn


set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution : ¬ (∀ {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V)
    (hK : WilliamsonShmoys.HasPlanarDrawingOn K), ∃ L : SimpleGraph V, K ≤ L ∧ WilliamsonShmoys.HasPlanarDrawingOn L ∧
      (letI : DecidableRel L.Adj := Classical.decRel L.Adj;
        3 * Fintype.card V - 6 = L.edgeFinset.card)) := by
  classical
  intro h
  let G : SimpleGraph (Fin 2) := ⊤
  have ordered (u v : Fin 2) (huv : u < v) : u = 0 ∧ v = 1 := by
    fin_cases u <;> fin_cases v <;> simp_all
  have hG : WilliamsonShmoys.HasPlanarDrawingOn G := by
    refine ⟨fun i => ((i.val : ℝ), 0), fun _ _ t => (t, 0), ?_, ?_, ?_⟩
    · intro u v huv
      apply Fin.ext
      have hh := congrArg Prod.fst huv
      change (u.val : ℝ) = (v.val : ℝ) at hh
      exact_mod_cast hh
    · intro u v huv _
      obtain ⟨rfl, rfl⟩ := ordered u v huv
      refine ⟨(continuous_id.prodMk continuous_const).continuousOn, ?_, by norm_num,
        by norm_num, ?_⟩
      · intro a _ b _ hab
        exact congrArg Prod.fst hab
      · intro t ht w htw
        have ht0 := ht.1
        have ht1 := ht.2
        have hh := congrArg Prod.fst htw
        fin_cases w <;> norm_num at hh <;> linarith
    · intro u v x y huv hxy _ _ hne
      obtain ⟨rfl, rfl⟩ := ordered u v huv
      obtain ⟨rfl, rfl⟩ := ordered x y hxy
      exact (hne rfl).elim
  obtain ⟨L, hL, _, hc⟩ := @h (Fin 2) inferInstance inferInstance G hG
  have heq : L = ⊤ := top_le_iff.mp hL
  subst L
  change 3 * Fintype.card (Fin 2) - 6 = _ at hc
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hc
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [hcard] at hc
  exact (by decide : ¬ (3 * Fintype.card (Fin 2) - 6 = 1)) hc

