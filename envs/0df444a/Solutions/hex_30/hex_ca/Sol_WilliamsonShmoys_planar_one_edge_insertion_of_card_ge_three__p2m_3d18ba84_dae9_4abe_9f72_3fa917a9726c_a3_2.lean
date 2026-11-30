-- Prove2me | solution 2 for WilliamsonShmoys.planar_one_edge_insertion_of_card_ge_three__p2m_3d18ba84_dae9_4abe_9f72_3fa917a9726c_a3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:46:00.04528+00:00
-- url     : https://prove2.me/submissions/b0c014a1-8afd-4884-9ddf-7e6e96fc38ec

import Theorems.hex_a0.hex_18.Thm_WilliamsonShmoys_planar_drawable_edge_upper_bound
import Theorems.hex_45.hex_4b.Thm_WilliamsonShmoys_exists_planar_tight_supergraph
import Theorems.hex_d3.hex_83.Thm_WilliamsonShmoys_planar_augment_unreachable_pair_e285668e
import Theorems.hex_64.hex_0a.Thm_WilliamsonShmoys_connected_planar_drawing_euler_formula
import Theorems.hex_e9.hex_97.Thm_WilliamsonShmoys_hasPlanarDrawingOn_of_le
import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Tactic

section
theorem aux_ec {W : Type} (G : SimpleGraph W) [Fintype G.edgeSet] : G.edgeFinset.card = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

theorem aux_T {W : Type} [Fintype W] [LinearOrder W] (G : SimpleGraph W) (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hc : 3 ≤ Fintype.card W) : ∃ K : SimpleGraph W, G ≤ K ∧ WilliamsonShmoys.HasPlanarDrawingOn K ∧ K.Connected ∧
      K.edgeSet.ncard + 6 = 3 * Fintype.card W ∧ ∀ L : SimpleGraph W, K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K := by
  obtain ⟨K, h1, h2, h3⟩ := WilliamsonShmoys.exists_planar_tight_supergraph G hG hc
  have mx : ∀ L : SimpleGraph W, K ≤ L → WilliamsonShmoys.HasPlanarDrawingOn L → L = K := by
    intro L hKL hL
    have hb := WilliamsonShmoys.planar_drawable_edge_upper_bound L hL hc
    have hs : K.edgeSet ⊆ L.edgeSet := SimpleGraph.edgeSet_mono hKL
    have he : K.edgeSet = L.edgeSet := Set.eq_of_subset_of_ncard_le hs (by omega) (Set.toFinite _)
    exact (SimpleGraph.edgeSet_inj.1 he).symm
  refine ⟨K, h1, h2, ?_, h3, mx⟩
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  refine ⟨fun u v => ?_⟩
  by_contra hr
  have huv : u ≠ v := fun e => hr (e ▸ SimpleGraph.Reachable.refl _)
  obtain ⟨M, m1, m2, m3⟩ := WilliamsonShmoys.planar_augment_unreachable_pair_e285668e K h2 u v huv hr
  exact m2 (mx M m1 m3)

theorem aux_core {W : Type} [Fintype W] [LinearOrder W] (G : SimpleGraph W) (hG : WilliamsonShmoys.HasPlanarDrawingOn G)
    (hc : 3 ≤ Fintype.card W) (hm : ∀ K : SimpleGraph W, G ≤ K → WilliamsonShmoys.HasPlanarDrawingOn K → K ≤ G) :
    G.edgeSet.ncard + 6 = 3 * Fintype.card W ∧ G.Connected := by
  obtain ⟨K, k1, k2, k3, k4, _⟩ := aux_T G hG hc
  have : K = G := le_antisymm (hm K k1 k2) k1
  subst this
  exact ⟨k4, k3⟩

theorem aux_le_of_ncard {W : Type} [Fintype W] {G K : SimpleGraph W} (h1 : G ≤ K) (h : K.edgeSet.ncard ≤ G.edgeSet.ncard) : K ≤ G := by
  have he : G.edgeSet = K.edgeSet := Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono h1) h (Set.toFinite _)
  exact (SimpleGraph.edgeSet_inj.1 he).ge

theorem aux_nc {W : Type} [Fintype W] (G : SimpleGraph W) (h : ¬ G.Connected) (hc : 0 < Fintype.card W) : ∃ u v, ¬ G.Reachable u v := by
  by_contra hn
  push Not at hn
  have : Nonempty W := Fintype.card_pos_iff.1 hc
  exact h ⟨hn⟩
end
set_option maxHeartbeats 400000

set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (hV : 3 <= Fintype.card V)
    (G : SimpleGraph V)
    (hG : HasPlanarDrawingOn G)
    (hG_not_connected : ¬ G.Connected) :
    ∃ K : SimpleGraph V,
      G ≤ K ∧ HasPlanarDrawingOn K ∧
      G.edgeSet.ncard < K.edgeSet.ncard  := by
  classical
  intros
  try casesm* _ ∧ _
  have mono : ∀ {W : Type} [Fintype W] [LinearOrder W] {G H : SimpleGraph W}, G ≤ H →
      WilliamsonShmoys.HasPlanarDrawingOn H → WilliamsonShmoys.HasPlanarDrawingOn G :=
    fun h1 h2 => WilliamsonShmoys.hasPlanarDrawingOn_of_le h1 h2
  have hdraw_ := hG
  obtain ⟨u_, v_, hr_⟩ := aux_nc _ hG_not_connected (by omega)
  obtain ⟨M, m1, m2, m3⟩ := WilliamsonShmoys.planar_augment_unreachable_pair_e285668e _ hdraw_ _ _ (by intro e; apply hr_; rw [e]) hr_
  first
    | (exact mono (by assumption) (by assumption))
    | (refine mono ?_ (by assumption)
       first
         | assumption
         | exact SimpleGraph.edgeSet_subset_edgeSet.1 (by assumption)
         | (intro a b hab; solve_by_elim))
    | (intro hD; exact mono (by assumption) hD)
    | (exact WilliamsonShmoys.connected_planar_drawing_euler_formula _ (by assumption) (by assumption))
    | (have hb := WilliamsonShmoys.planar_drawable_edge_upper_bound _ hdraw_ (by omega)
       first
         | omega
         | (rw [aux_ec]; omega)
         | (simp only [aux_ec] at *; omega)
         | (push_cast; omega))
    | (have key := aux_core _ hdraw_ (by omega) (by
         intro K h1 h2
         first
           | (refine le_of_eq ?_
              apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h | exact SimpleGraph.edgeSet_mono h1
              done)
           | (refine ge_of_eq ?_
              apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h | exact SimpleGraph.edgeSet_mono h1
              done)
           | (apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h | exact SimpleGraph.edgeSet_mono h1
              done)
           | (intro a b hab
              apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h
              done)
           | (refine aux_le_of_ncard h1 ?_
              first
                | (apply_assumption; all_goals first | assumption | exact fun a b h => h1 h
                   done)
                | (simp only [← aux_ec]; apply_assumption; all_goals first | assumption | exact fun a b h => h1 h
                   done))
           | (by_contra hn
              have hlt : _ < K := lt_of_le_not_ge h1 hn
              exfalso
              apply_assumption
              all_goals first | exact hlt | assumption
              done))
       obtain ⟨c1, c2⟩ := key
       first
         | assumption
         | omega
         | (rw [aux_ec]; omega)
         | (simp only [aux_ec] at *; omega)
         | (refine ⟨?_, ?_⟩ <;> first | assumption | omega | (rw [aux_ec]; omega))
         | exact c2.preconnected)
    | (obtain ⟨K, k1, k2, k3, k4, k5⟩ := aux_T _ hdraw_ (by omega)
       refine ⟨K, ?_⟩
       repeat' apply And.intro
       all_goals first
         | assumption
         | exact k5
         | exact fun a b h => k1 h
         | exact SimpleGraph.edgeSet_mono k1
         | omega
         | (rw [aux_ec]; omega)
         | (simp only [aux_ec]; omega)
         | (intro L h1 h2; exact k5 L h1 h2)
         | (intro L h1 h2; exact k5 L h2 h1)
         | exact Finset.card_le_card (SimpleGraph.edgeFinset_mono k1)
         | exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono k1) (Set.toFinite _)
         | (intro h; have e := le_antisymm h k1; rw [e] at k3; exact absurd k3 (by assumption))
         | (intro h; rw [h] at k3; exact absurd k3 (by assumption))
         | (intro h; rw [h] at k3; exact absurd (k3.preconnected _ _) (by assumption))
         | (intro h; have e := le_antisymm h k1; rw [e] at k3; exact absurd (k3.preconnected _ _) (by assumption))
         | (intro h; rw [← h] at k3; exact absurd k3 (by assumption))
         | (refine lt_of_le_of_ne k1 (fun h => ?_); rw [← h] at k3; exact absurd k3 (by assumption)))
    | (
       refine ⟨M, ?_⟩
       repeat' apply And.intro
       all_goals first
         | assumption
         | exact lt_of_le_of_ne m1 (Ne.symm m2)
         | (intro h; exact m2 (le_antisymm h m1))
         | exact SimpleGraph.edgeSet_ssubset_edgeSet.2 (lt_of_le_of_ne m1 (Ne.symm m2))
         | exact Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.2 (lt_of_le_of_ne m1 (Ne.symm m2))) (Set.toFinite _)
         | exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.2 (lt_of_le_of_ne m1 (Ne.symm m2)))
         | exact SimpleGraph.edgeSet_mono m1
         | (intro h; exact m2 (SimpleGraph.edgeSet_injective (Set.Subset.antisymm h (SimpleGraph.edgeSet_mono m1))))
         | exact Ne.symm m2
         | exact fun a b h => m1 h)
    | (-- no graph given: extend the empty graph
       rename_i V i1 i2 hc
       have hbot : WilliamsonShmoys.HasPlanarDrawingOn (⊥ : SimpleGraph V) := by
         refine ⟨fun v => ((((Fintype.equivFin V) v : ℕ) : ℝ), 0), fun _ _ _ => (0, 0), ?_, ?_, ?_⟩
         · intro a b h
           have := congrArg Prod.fst h
           simp only [Nat.cast_inj] at this
           exact (Fintype.equivFin V).injective (Fin.ext this)
         · intro u v _ h; exact h.elim
         · intro u v x y _ _ h; exact h.elim
       obtain ⟨K, k1, k2, k3, k4, k5⟩ := aux_T ⊥ hbot (by omega)
       refine ⟨K, ?_⟩
       repeat' apply And.intro
       all_goals first
         | assumption
         | exact k5
         | omega
         | (rw [aux_ec]; omega))
    | (-- maximal graphs are connected, for any number of vertices
       have aux : ∀ {W : Type} [Fintype W] [LinearOrder W] (G : SimpleGraph W), WilliamsonShmoys.HasPlanarDrawingOn G →
           (∀ M : SimpleGraph W, G ≤ M → WilliamsonShmoys.HasPlanarDrawingOn M → M = G) → ∀ u v, G.Reachable u v := by
         intro W _ _ G hG hm u v
         by_contra hr
         have huv : u ≠ v := fun e => hr (e ▸ SimpleGraph.Reachable.refl _)
         obtain ⟨M, m1, m2, m3⟩ := WilliamsonShmoys.planar_augment_unreachable_pair_e285668e G hG u v huv hr
         exact m2 (hm M m1 m3)
       have pre := aux _ hdraw_ (by
         intro M h1 h2
         first
           | (apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h | exact SimpleGraph.edgeSet_mono h1
              done)
           | (refine le_antisymm ?_ h1
              apply_assumption
              all_goals first | assumption | exact fun a b h => h1 h
              done))
       first
         | exact pre
         | (have : Nonempty _ := Fintype.card_pos_iff.1 (by omega)
            exact ⟨pre⟩))
    | (-- equality in the edge bound forces connectivity
       obtain ⟨K, k1, k2, k3, k4, k5⟩ := aux_T _ hdraw_ (by omega)
       have hc6 : K.edgeSet.ncard = _ := rfl
       have key : K ≤ _ := aux_le_of_ncard k1 (by
         first
           | omega
           | (simp only [aux_ec] at *; omega)
           | (push_cast at *; omega))
       have e := le_antisymm key k1
       subst e
       first | exact k3 | exact k3.preconnected)
    | (intro hD
       have hb := WilliamsonShmoys.planar_drawable_edge_upper_bound _ hD (by simp)
       have htop : ∀ (M : SimpleGraph (Fin 5)), (∀ x y : Fin 5, x ≠ y → M.Adj x y) → M.edgeSet.ncard = 10 := by
         intro M hM
         have : M = ⊤ := by
           ext x y
           exact ⟨fun h => h.ne, fun h => hM x y h⟩
         subst this
         rw [← aux_ec]
         decide
       rw [htop _ (by assumption)] at hb
       simp at hb)

