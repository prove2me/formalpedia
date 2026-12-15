-- Prove2me | solution 1 for GalazkaWdowicka2026.forest
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T03:30:08.116484+00:00
-- url     : https://prove2.me/submissions/59e8064f-1c22-487b-828e-acf8e6fbf045

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Theorems.hex_e7.hex_d8.Thm_GalazkaWdowicka2026_reduction
import Mathlib

namespace GalazkaWdowicka2026
open Finset

lemma exists_leaf_edge {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (he : T.edgeFinset.Nonempty) :
    ∃ v w : V, T.Adj v w ∧ T.degree v = 1 := by
  classical
  letI : Nonempty V := by
    obtain ⟨e, he⟩ := he
    induction e using Sym2.ind with
    | _ x y => exact ⟨x⟩
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length T
  have hnil : ¬p.Nil := by
    obtain ⟨e, he⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : T.Adj x y := by simpa using he
      have hlen := hmax x y (SimpleGraph.Path.singleton hadj) (SimpleGraph.Path.singleton hadj).isPath
      simp at hlen
      grind
  refine ⟨u, p.snd, p.adj_snd hnil, ?_⟩
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hnil, fun w hadj => ?_⟩
  apply hT.eq_snd_of_adj_start hp hadj
  have hcons : ¬(p.cons hadj.symm).IsPath := by
    intro hc
    have := hmax _ _ _ hc
    simp [SimpleGraph.Walk.length_cons] at this
  grind [hp.cons]

lemma mem_delete_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v w : V) (e : Sym2 V) :
    e ∈ (T.deleteEdges ({s(v,w)} : Set (Sym2 V))).edgeFinset ↔
      e ∈ T.edgeFinset ∧ e ≠ s(v,w) := by
  simp [SimpleGraph.mem_edgeFinset]

lemma uncovered_delete_of_mem_left {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X : Finset V) {v w : V}
    (hv : v ∈ X) :
    uncovered T X = uncovered (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) X := by
  ext e
  by_cases he : e = s(v,w)
  · subst e
    simp [uncovered, hv]
  · simp [uncovered, mem_delete_edgeFinset, he]

lemma uncovered_delete_of_mem_right {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X : Finset V) {v w : V}
    (hw : w ∈ X) :
    uncovered T X = uncovered (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) X := by
  ext e
  by_cases he : e = s(v,w)
  · subst e
    simp [uncovered, hw]
  · simp [uncovered, mem_delete_edgeFinset, he]

lemma uncovered_delete_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X : Finset V) {v w : V}
    (hv : v ∉ X) (hw : w ∉ X) (hadj : T.Adj v w) :
    uncovered T X = insert s(v,w)
      (uncovered (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) X) := by
  ext e
  by_cases he : e = s(v,w)
  · subst e
    simp [uncovered, hv, hw, hadj]
  · simp [uncovered, mem_delete_edgeFinset, he]

lemma fcost_delete_of_mem_left {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v w : V}
    (hv : v ∈ X) :
    fcostB T b X = fcostB (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) b X := by
  rw [fcostB, fcostB, uncovered_delete_of_mem_left T X hv]

lemma fcost_delete_of_mem_right {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v w : V}
    (hw : w ∈ X) :
    fcostB T b X = fcostB (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) b X := by
  rw [fcostB, fcostB, uncovered_delete_of_mem_right T X hw]

lemma fcost_delete_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v w : V}
    (hv : v ∉ X) (hw : w ∉ X) (hadj : T.Adj v w) :
    fcostB T b X = fcostB (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) b X + 1 := by
  have hnot : s(v,w) ∉ uncovered (T.deleteEdges ({s(v,w)} : Set (Sym2 V))) X := by
    simp [uncovered, mem_delete_edgeFinset]
  rw [fcostB, fcostB, uncovered_delete_of_not_mem T X hv hw hadj,
    card_insert_of_notMem hnot]
  omega

lemma uncovered_erase_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) (v : V)
    (hiso : ∀ z, ¬T.Adj v z) :
    uncovered T (X.erase v) = uncovered T X := by
  by_cases hv : v ∈ X
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx : v = x
      · subst x
        have hiso' : ∀ z, ¬T.Adj z v := fun z h => hiso z h.symm
        simp [uncovered, hv, hiso, hiso', eq_comm]
      by_cases hy : v = y
      · subst y
        have hiso' : ∀ z, ¬T.Adj z v := fun z h => hiso z h.symm
        simp [uncovered, hv, hiso, hiso', eq_comm]
      simp only [uncovered, mem_filter, mem_erase, not_and]
      constructor
      · rintro ⟨heT, h⟩
        refine ⟨heT, fun z hz => ?_⟩
        apply h z hz
        have hz' : z = x ∨ z = y := by simpa only [Sym2.mem_iff] using hz
        rintro rfl
        rcases hz' with rfl | rfl <;> contradiction
      · rintro ⟨heT, h⟩
        exact ⟨heT, fun z hz _ => h z hz⟩
  · rw [erase_eq_of_notMem hv]

lemma uncovered_insert_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X : Finset V) (v : V)
    (hiso : ∀ z, ¬T.Adj v z) :
    uncovered T (insert v X) = uncovered T X := by
  by_cases hv : v ∈ X
  · rw [insert_eq_of_mem hv]
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx : v = x
      · subst x
        have hiso' : ∀ z, ¬T.Adj z v := fun z h => hiso z h.symm
        simp [uncovered, hv, hiso, hiso', eq_comm]
      by_cases hy : v = y
      · subst y
        have hiso' : ∀ z, ¬T.Adj z v := fun z h => hiso z h.symm
        simp [uncovered, hv, hiso, hiso', eq_comm]
      simp only [uncovered, mem_filter, mem_insert, not_or]
      constructor
      · rintro ⟨heT, h⟩
        refine ⟨heT, fun z hz => (h z hz).2⟩
      · rintro ⟨heT, h⟩
        refine ⟨heT, fun z hz => ⟨?_, h z hz⟩⟩
        have hz' : z = x ∨ z = y := by simpa only [Sym2.mem_iff] using hz
        rintro rfl
        rcases hz' with rfl | rfl <;> contradiction

lemma fcost_erase_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v : V}
    (hv : v ∈ X) (hiso : ∀ z, ¬T.Adj v z) :
    fcostB T b X = fcostB T b (X.erase v) + b v := by
  rw [fcostB, fcostB, uncovered_erase_of_isolated T b X v hiso]
  have hs := add_sum_erase X b hv
  omega

lemma fcost_insert_zero_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v : V}
    (hv : b v = 0) (hiso : ∀ z, ¬T.Adj v z) :
    fcostB T b (insert v X) = fcostB T b X := by
  by_cases hmem : v ∈ X
  · rw [insert_eq_of_mem hmem]
  · rw [fcostB, fcostB, uncovered_insert_of_isolated T X v hiso, sum_insert hmem, hv]
    omega

lemma sum_update_pred_of_mem {V : Type*} [DecidableEq V] (b : V → ℕ)
    (X : Finset V) {u : V} (hu : u ∈ X) (hb : 0 < b u) :
    (∑ x ∈ X, b x) = (∑ x ∈ X, Function.update b u (b u - 1) x) + 1 := by
  rw [sum_update_of_mem hu]
  have hs := add_sum_erase X b hu
  simp only [Function.update_self, sdiff_singleton_eq_erase]
  omega

lemma sum_update_pred_of_not_mem {V : Type*} [DecidableEq V] (b : V → ℕ)
    (X : Finset V) {u : V} (hu : u ∉ X) :
    (∑ x ∈ X, b x) = ∑ x ∈ X, Function.update b u (b u - 1) x := by
  apply sum_congr rfl
  intro x hx
  rw [Function.update_of_ne]
  intro hxu
  subst x
  exact hu hx

lemma fcost_delete_update_pred {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {v u : V}
    (hv : v ∉ X) (hb : 0 < b u) (hadj : T.Adj v u) :
    fcostB T b X = fcostB (T.deleteEdges ({s(v,u)} : Set (Sym2 V)))
      (Function.update b u (b u - 1)) X + 1 := by
  by_cases hu : u ∈ X
  · rw [fcost_delete_of_mem_right T b X (v := v) (w := u) hu]
    unfold fcostB
    rw [sum_update_pred_of_mem b X hu hb]
    omega
  · rw [fcost_delete_of_not_mem T b X hv hu hadj]
    unfold fcostB
    rw [sum_update_pred_of_not_mem b X hu]

lemma uncovered_insert_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X : Finset V) (u : V) :
    uncovered T (insert u X) ⊆ uncovered T X := by
  intro e he
  simp only [uncovered, mem_filter] at he ⊢
  exact ⟨he.1, fun z hz hzx => he.2 z hz (mem_insert_of_mem hzx)⟩

lemma fcost_insert_zero_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (X : Finset V) {u : V}
    (hu : b u = 0) : fcostB T b (insert u X) ≤ fcostB T b X := by
  by_cases hmem : u ∈ X
  · rw [insert_eq_of_mem hmem]
  · unfold fcostB
    rw [sum_insert hmem, hu]
    have hc := card_le_card (uncovered_insert_subset T X u)
    omega

lemma bmatching_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {T U : SimpleGraph V} [DecidableRel T.Adj] [DecidableRel U.Adj]
    {b : V → ℕ} {M : Finset (Sym2 V)} (hsub : U.edgeFinset ⊆ T.edgeFinset)
    (hM : IsBMatching U b M) : IsBMatching T b M :=
  ⟨hM.1.trans hsub, hM.2⟩

lemma fcost_update_pred_erase_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (b : V → ℕ) (Y : Finset V) {v u : V}
    (hv : v ∈ Y) (hvu : v ≠ u) (hbv : 0 < b v) (hbu : 0 < b u)
    (hiso : ∀ z, ¬(T.deleteEdges ({s(v,u)} : Set (Sym2 V))).Adj v z) :
    fcostB (T.deleteEdges ({s(v,u)} : Set (Sym2 V)))
        (Function.update b u (b u - 1)) (Y.erase v) + 1 ≤ fcostB T b Y := by
  let U := T.deleteEdges ({s(v,u)} : Set (Sym2 V))
  rw [fcost_delete_of_mem_left T b Y (v := v) (w := u) hv]
  change fcostB U (Function.update b u (b u - 1)) (Y.erase v) + 1 ≤ fcostB U b Y
  rw [fcost_erase_of_isolated U b Y hv hiso]
  by_cases hu : u ∈ Y.erase v
  · have hs := sum_update_pred_of_mem b (Y.erase v) hu hbu
    unfold fcostB
    unfold fcostB at hs
    omega
  · have hs := sum_update_pred_of_not_mem b (Y.erase v) hu
    unfold fcostB
    unfold fcostB at hs
    omega

lemma bmatching_insert_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (b : V → ℕ) (M : Finset (Sym2 V))
    {v u : V} (hadj : T.Adj v u) (hbv : 0 < b v) (hbu : 0 < b u)
    (hiso : ∀ z, ¬(T.deleteEdges ({s(v,u)} : Set (Sym2 V))).Adj v z)
    (hM : IsBMatching (T.deleteEdges ({s(v,u)} : Set (Sym2 V)))
      (Function.update b u (b u - 1)) M) :
    IsBMatching T b (insert s(v,u) M) := by
  let U := T.deleteEdges ({s(v,u)} : Set (Sym2 V))
  have heM : s(v,u) ∉ M := by
    intro hm
    have heU := hM.1 hm
    exact ((mem_delete_edgeFinset T v u s(v,u)).1 heU).2 rfl
  have heT : s(v,u) ∈ T.edgeFinset := by simpa using hadj
  have hsub : M ⊆ T.edgeFinset := by
    intro e he
    exact ((mem_delete_edgeFinset T v u e).1 (hM.1 he)).1
  have hMv : M.filter (fun e => v ∈ e) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    induction f using Sym2.ind with
    | _ x y =>
      have hmem := mem_filter.1 hf
      have heU : s(x,y) ∈ U.edgeSet := SimpleGraph.mem_edgeFinset.1 (hM.1 hmem.1)
      have hxy : U.Adj x y := (SimpleGraph.mem_edgeSet U).1 heU
      have hvxy : v = x ∨ v = y := by simpa only [Sym2.mem_iff] using hmem.2
      rcases hvxy with rfl | rfl
      · exact hiso y hxy
      · exact hiso x hxy.symm
  refine ⟨?_, ?_⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · exact heT
    · exact hsub he
  · intro z
    by_cases hzv : z = v
    · subst z
      have hf : (insert s(v,u) M).filter (fun e => v ∈ e) = {s(v,u)} := by
        ext e
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨he | hm, hmem⟩
          · exact he
          · have hn : e ∈ M.filter (fun e => v ∈ e) := mem_filter.2 ⟨hm, hmem⟩
            rw [hMv] at hn
            simp at hn
        · intro he
          subst e
          exact ⟨Or.inl rfl, Sym2.mem_mk_left v u⟩
      rw [hf, card_singleton]
      omega
    by_cases hzu : z = u
    · subst z
      have hf : (insert s(v,u) M).filter (fun e => u ∈ e) =
          insert s(v,u) (M.filter (fun e => u ∈ e)) := by
        ext e
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hm, hmem⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm, hmem⟩
        · rintro (rfl | ⟨hm, hmem⟩)
          · exact ⟨Or.inl rfl, Sym2.mem_mk_right v u⟩
          · exact ⟨Or.inr hm, hmem⟩
      have hn : s(v,u) ∉ M.filter (fun e => u ∈ e) := by
        intro hm
        exact heM (mem_filter.1 hm).1
      rw [hf, card_insert_of_notMem hn]
      have hc := hM.2 u
      simp only [Function.update_self] at hc
      omega
    · have hf : (insert s(v,u) M).filter (fun e => z ∈ e) =
          M.filter (fun e => z ∈ e) := by
        ext e
        simp only [mem_filter, mem_insert]
        have hze : z ∉ s(v,u) := by simp [Sym2.mem_iff, hzv, hzu]
        constructor
        · rintro ⟨rfl | hm, hmem⟩
          · exact False.elim (hze hmem)
          · exact ⟨hm, hmem⟩
        · rintro ⟨hm, hmem⟩
          exact ⟨Or.inr hm, hmem⟩
      rw [hf]
      have hc := hM.2 z
      rwa [Function.update_of_ne hzu] at hc

theorem optimal_matching_aux (k : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsAcyclic → ∀ b : V → ℕ, T.edgeFinset.card = k →
      ∃ (X : Finset V) (M : Finset (Sym2 V)),
        IsBMatching T b M ∧ fcostB T b X = M.card ∧
          ∀ Y, fcostB T b X ≤ fcostB T b Y := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ T _ hT b hk
    by_cases he : T.edgeFinset.Nonempty
    · obtain ⟨v, u, hadj, hdeg⟩ := exists_leaf_edge T hT he
      let U := T.deleteEdges ({s(v,u)} : Set (Sym2 V))
      let b' := Function.update b u (b u - 1)
      have hedge : s(v,u) ∈ T.edgeFinset := by simpa using hadj
      have hUe : U.edgeFinset = T.edgeFinset.erase s(v,u) := by
        ext e
        simp only [U, mem_delete_edgeFinset, mem_erase]
        tauto
      have hcard : U.edgeFinset.card < k := by
        rw [hUe, ← hk]
        exact card_erase_lt_of_mem hedge
      have hUac : U.IsAcyclic := hT.anti (SimpleGraph.deleteEdges_le _)
      obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
      have huw : u = w := huniq u hadj
      have huniq' : ∀ z, T.Adj v z → z = u := by
        intro z hz
        exact (huniq z hz).trans huw.symm
      have hiso : ∀ z, ¬U.Adj v z := by
        intro z hz
        have hz' := SimpleGraph.deleteEdges_adj.1 hz
        have hzu := huniq' z hz'.1
        subst z
        exact hz'.2 (by simp)
      have hsub : U.edgeFinset ⊆ T.edgeFinset := by
        intro e he
        exact ((mem_delete_edgeFinset T v u e).1 he).1
      have hvu : v ≠ u := hadj.ne
      by_cases hbv0 : b v = 0
      · obtain ⟨X, M, hM, hEq, hMin⟩ := ih _ hcard U hUac b rfl
        refine ⟨insert v X, M, bmatching_of_subset hsub hM, ?_, ?_⟩
        · calc
            fcostB T b (insert v X) = fcostB U b (insert v X) :=
              fcost_delete_of_mem_left T b (insert v X) (mem_insert_self v X)
            _ = fcostB U b X := fcost_insert_zero_of_isolated U b X hbv0 hiso
            _ = M.card := hEq
        · intro Y
          by_cases hvY : v ∈ Y
          · calc
              fcostB T b (insert v X) = fcostB U b X := by
                rw [fcost_delete_of_mem_left T b (insert v X) (mem_insert_self v X),
                  fcost_insert_zero_of_isolated U b X hbv0 hiso]
              _ ≤ fcostB U b (insert v Y) := hMin _
              _ = fcostB U b Y := fcost_insert_zero_of_isolated U b Y hbv0 hiso
              _ = fcostB T b Y := (fcost_delete_of_mem_left T b Y hvY).symm
          · calc
              fcostB T b (insert v X) = fcostB U b X := by
                rw [fcost_delete_of_mem_left T b (insert v X) (mem_insert_self v X),
                  fcost_insert_zero_of_isolated U b X hbv0 hiso]
              _ ≤ fcostB U b (insert v Y) := hMin _
              _ = fcostB U b Y := fcost_insert_zero_of_isolated U b Y hbv0 hiso
              _ ≤ fcostB T b Y := by
                by_cases huY : u ∈ Y
                · exact (fcost_delete_of_mem_right T b Y huY).symm.le
                · rw [fcost_delete_of_not_mem T b Y hvY huY hadj]
                  change fcostB U b Y ≤ fcostB U b Y + 1
                  omega
      · have hbv : 0 < b v := Nat.pos_of_ne_zero hbv0
        by_cases hbu0 : b u = 0
        · obtain ⟨X, M, hM, hEq, hMin⟩ := ih _ hcard U hUac b rfl
          have hXv : v ∉ X := by
            intro hv
            have hle := hMin (X.erase v)
            have heq := fcost_erase_of_isolated U b X hv hiso
            omega
          have hXnorm : fcostB U b (insert u X) = fcostB U b X :=
            le_antisymm (fcost_insert_zero_le U b X hbu0) (hMin _)
          refine ⟨insert u X, M, bmatching_of_subset hsub hM, ?_, ?_⟩
          · calc
              fcostB T b (insert u X) = fcostB U b (insert u X) :=
                fcost_delete_of_mem_right T b (insert u X) (mem_insert_self u X)
              _ = fcostB U b X := hXnorm
              _ = M.card := hEq
          · intro Y
            have hnorm : fcostB U b (insert u (Y.erase v)) ≤ fcostB T b Y := by
              by_cases hvY : v ∈ Y
              · calc
                  fcostB U b (insert u (Y.erase v)) ≤ fcostB U b (Y.erase v) :=
                    fcost_insert_zero_le U b _ hbu0
                  _ ≤ fcostB U b Y := by
                    rw [fcost_erase_of_isolated U b Y hvY hiso]
                    omega
                  _ = fcostB T b Y := (fcost_delete_of_mem_left T b Y hvY).symm
              · rw [erase_eq_of_notMem hvY]
                by_cases huY : u ∈ Y
                · rw [insert_eq_of_mem huY]
                  exact (fcost_delete_of_mem_right T b Y huY).symm.le
                · calc
                    fcostB U b (insert u Y) ≤ fcostB U b Y :=
                      fcost_insert_zero_le U b _ hbu0
                    _ ≤ fcostB T b Y := by
                      rw [fcost_delete_of_not_mem T b Y hvY huY hadj]
                      change fcostB U b Y ≤ fcostB U b Y + 1
                      omega
            calc
              fcostB T b (insert u X) = fcostB U b (insert u X) :=
                fcost_delete_of_mem_right T b (insert u X) (mem_insert_self u X)
              _ = fcostB U b X := hXnorm
              _ ≤ fcostB U b (insert u (Y.erase v)) := hMin _
              _ ≤ fcostB T b Y := hnorm
        · have hbu : 0 < b u := Nat.pos_of_ne_zero hbu0
          obtain ⟨X, M, hM, hEq, hMin⟩ := ih _ hcard U hUac b' rfl
          have hXv : v ∉ X := by
            intro hv
            have hle := hMin (X.erase v)
            have heq := fcost_erase_of_isolated U b' X hv hiso
            have hbv' : 0 < b' v := by
              simp only [b', Function.update_of_ne hvu]
              exact hbv
            omega
          have heM : s(v,u) ∉ M := by
            intro hm
            exact ((mem_delete_edgeFinset T v u s(v,u)).1 (hM.1 hm)).2 rfl
          have hMnew : IsBMatching T b (insert s(v,u) M) :=
            bmatching_insert_leaf T b M hadj hbv hbu hiso hM
          have hXcost : fcostB T b X = fcostB U b' X + 1 :=
            fcost_delete_update_pred T b X hXv hbu hadj
          refine ⟨X, insert s(v,u) M, hMnew, ?_, ?_⟩
          · rw [hXcost, hEq, card_insert_of_notMem heM]
          · intro Y
            by_cases hvY : v ∈ Y
            · calc
                fcostB T b X = fcostB U b' X + 1 := hXcost
                _ ≤ fcostB U b' (Y.erase v) + 1 := Nat.add_le_add_right (hMin _) 1
                _ ≤ fcostB T b Y :=
                  fcost_update_pred_erase_le T b Y hvY hvu hbv hbu hiso
            · calc
                fcostB T b X = fcostB U b' X + 1 := hXcost
                _ ≤ fcostB U b' Y + 1 := Nat.add_le_add_right (hMin _) 1
                _ = fcostB T b Y := (fcost_delete_update_pred T b Y hvY hbu hadj).symm
    · have he0 : T.edgeFinset = ∅ := not_nonempty_iff_eq_empty.mp he
      refine ⟨∅, ∅, ?_, ?_, ?_⟩
      · simp [IsBMatching]
      · simp [fcostB, uncovered, he0]
      · intro Y
        simp [fcostB, uncovered, he0]

lemma bmatching_card_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (M : Finset (Sym2 V))
    (hM : IsBMatching T (fun _ => 2) M) : M.card ≤ Fintype.card V := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  letI : Fintype G.edgeSet := G.fintypeEdgeSet
  have hdiag : Disjoint (M : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e heM heDiag
    exact T.not_isDiag_of_mem_edgeFinset (hM.1 heM) heDiag
  have hGset : G.edgeSet = (M : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff]
    exact ⟨fun h => h.1, fun he => ⟨he, fun hd => (Set.disjoint_left.1 hdiag) he hd⟩⟩
  have hGfin : G.edgeFinset = M := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hGset]
    rfl
  have hinc (v : V) : G.incidenceFinset v = M.filter (fun e => v ∈ e) := by
    ext e
    rw [SimpleGraph.mem_incidenceFinset, mem_filter]
    change (e ∈ G.edgeSet ∧ v ∈ e) ↔ e ∈ M ∧ v ∈ e
    rw [hGset]
    rfl
  have hdeg (v : V) : G.degree v ≤ 2 := by
    rw [← G.card_incidenceFinset_eq_degree, hinc]
    exact hM.2 v
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hnat : Nat.card G.edgeSet = M.card := by
    calc
      Nat.card G.edgeSet = Nat.card (M : Set (Sym2 V)) :=
        congrArg (fun s : Set (Sym2 V) => Nat.card s) hGset
      _ = Fintype.card (M : Set (Sym2 V)) := Nat.card_eq_fintype_card
      _ = M.card := Fintype.card_coe M
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hnat] at hsum
  have hle : (∑ v : V, G.degree v) ≤ ∑ _v : V, 2 :=
    sum_le_sum fun v _ => hdeg v
  simp only [sum_const, card_univ, smul_eq_mul] at hle
  omega


end GalazkaWdowicka2026

namespace GalazkaWdowicka2026
open Finset

theorem optimal_matching {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic) (b : V → ℕ) :
    ∃ (X : Finset V) (M : Finset (Sym2 V)),
      IsBMatching T b M ∧ fcostB T b X = M.card ∧
        ∀ Y, fcostB T b X ≤ fcostB T b Y :=
  optimal_matching_aux T.edgeFinset.card T hT b rfl

end GalazkaWdowicka2026

open GalazkaWdowicka2026 Finset

lemma bmatching_le_fcost {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (b : V → ℕ) (M : Finset (Sym2 V))
    (hM : IsBMatching T b M) (X : Finset V) : M.card ≤ fcostB T b X := by
  have hsub : M ⊆ uncovered T X ∪ X.biUnion (fun v => M.filter (fun e => v ∈ e)) := by
    intro e he
    by_cases h : ∃ v ∈ X, v ∈ e
    · obtain ⟨v, hv, hve⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨he, hve⟩⟩)
    · refine mem_union_left _ ?_
      simp only [uncovered, mem_filter]
      exact ⟨hM.1 he, fun v hve hvX => h ⟨v, hvX, hve⟩⟩
  calc
    M.card ≤ _ := card_le_card hsub
    _ ≤ (uncovered T X).card + (X.biUnion (fun v => M.filter (fun e => v ∈ e))).card :=
      card_union_le _ _
    _ ≤ (uncovered T X).card + ∑ v ∈ X, b v :=
      Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun v _ => hM.2 v)) _
    _ = fcostB T b X := by rw [fcostB, Nat.add_comm]

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsAcyclic) (hn : 1 ≤ Fintype.card V) :
    cerNum (corona T (fun _ => 1)) = 2 * Fintype.card V - pathCoverNum T := by
  classical
  obtain ⟨X, M, hM, hEq, hMin⟩ := optimal_matching T hT (fun _ => 2)
  have hmax (N : Finset (Sym2 V)) (hN : IsBMatching T (fun _ => 2) N) :
      N.card ≤ M.card := by
    calc
      N.card ≤ fcostB T (fun _ => 2) X :=
        bmatching_le_fcost (fun _ => 2) N hN X
      _ = M.card := hEq
  have hsub : (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))) ≤ T := by
    rw [SimpleGraph.fromEdgeSet_le]
    intro e he
    exact SimpleGraph.mem_edgeFinset.1 (hM.1 he.1)
  have hac : (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).IsAcyclic := hT.anti hsub
  have hpc : pathCoverNum T = Fintype.card V - M.card := by
    unfold pathCoverNum
    apply IsLeast.csInf_eq
    refine ⟨⟨M, hM.1, hM.2, hac, rfl⟩, ?_⟩
    rintro p ⟨N, hNs, hNd, hNa, rfl⟩
    exact Nat.sub_le_sub_left (hmax N ⟨hNs, hNd⟩) (Fintype.card V)
  have hfX : IsFMin T (fun _ => 1) X := by
    intro Y
    simpa [fcost] using hMin Y
  have hfval : fcost T (fun _ => 1) X = M.card := by
    simpa [fcost] using hEq
  have hfmin : fmin T (fun _ => 1) = M.card := by
    calc
      fmin T (fun _ => 1) = fcost T (fun _ => 1) X :=
        IsLeast.csInf_eq ⟨⟨X, rfl⟩, by rintro _ ⟨Y, rfl⟩; exact hfX Y⟩
      _ = M.card := hfval
  have hcer := (GalazkaWdowicka2026.reduction T (fun _ => 1) (fun _ => Nat.le_refl 1)).1
  have hR : R (fun _ : V => 1) = Fintype.card V := by simp [R]
  have hMn : M.card ≤ Fintype.card V := bmatching_card_le_card T M hM
  rw [hcer, hR, hfmin, hpc]
  omega

#print axioms solution
