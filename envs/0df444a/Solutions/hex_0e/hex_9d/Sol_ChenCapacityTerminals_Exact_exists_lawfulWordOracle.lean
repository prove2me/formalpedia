-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.exists_lawfulWordOracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:27:18.614055+00:00
-- url     : https://prove2.me/submissions/ae6a8e74-383a-4380-b448-2bdf08ddd6ad

import Theorems.hex_95.hex_b4.Thm_FlowsNetworks_MaxFlow_max_flow_min_cut
import Theorems.hex_31.hex_fd.Thm_FlowsNetworks_MaxFlow_integrity_theorem
import Definitions.hex_d3.hex_bb.Def_ChenCapacityTerminals_Exact_WordExecution

set_option autoImplicit false
open scoped BigOperators
open ChenCapacityTerminals.Exact
namespace ChenCapacityTerminals.Exact

private lemma list_sum_get {α : Type} [AddCommMonoid α] (l : List Arc) (q : Arc → α) :
    (l.map q).sum = ∑ i : Fin l.length, q (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.get_eq_getElem, List.length_cons]
      rw [Fin.sum_univ_succ, ih, add_comm]
      simp
      exact add_comm _ _

private lemma weight_eq_sum (G : Network) (A C : Finset ℕ) :
    weight G A C = ∑ i : Fin G.arcs.length,
      if (G.arcs.get i).tail ∈ A ∧ (G.arcs.get i).head ∈ C then (G.arcs.get i).capacity else 0 := by
  exact list_sum_get G.arcs _

private lemma weight_nonneg (G : Network) (hG : G.Valid) (A C : Finset ℕ) : 0 ≤ weight G A C := by
  rw [weight_eq_sum]
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : (G.arcs.get i).tail ∈ A ∧ (G.arcs.get i).head ∈ C
  · simp only [List.get_eq_getElem] at h ⊢
    rw [if_pos h]
    exact (hG _ (List.get_mem _ _)).2.2
  · simp only [List.get_eq_getElem] at h ⊢
    rw [if_neg h]

private lemma arc_capacity_le_weight (G : Network) (hG : G.Valid) (e : Arc)
    (he : e ∈ G.arcs) : e.capacity ≤ weight G {e.tail} {e.head} := by
  unfold weight
  have hnonneg : ∀ x ∈ G.arcs.map (fun a =>
      if a.tail ∈ ({e.tail} : Finset ℕ) ∧ a.head ∈ ({e.head} : Finset ℕ) then a.capacity else 0), 0 ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    by_cases h : a.tail ∈ ({e.tail} : Finset ℕ) ∧ a.head ∈ ({e.head} : Finset ℕ)
    · simp only [if_pos h]
      exact (hG _ ha).2.2
    · simp only [Finset.mem_singleton] at h ⊢
      rw [if_neg h]
  have hmem : (if e.tail ∈ ({e.tail} : Finset ℕ) ∧ e.head ∈ ({e.head} : Finset ℕ)
      then e.capacity else 0) ∈ G.arcs.map (fun a =>
      if a.tail ∈ ({e.tail} : Finset ℕ) ∧ a.head ∈ ({e.head} : Finset ℕ) then a.capacity else 0) :=
    List.mem_map_of_mem he
  simpa using List.single_le_sum hnonneg _ hmem

private lemma pair_capacity_sum (G : Network) (u v : ℕ) :
    (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u ∧ (G.arcs.get i).head = v then
      (G.arcs.get i).capacity else 0) = weight G {u} {v} := by
  rw [weight_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (G.arcs.get i).tail = u ∧ (G.arcs.get i).head = v
  · simp only [List.get_eq_getElem] at h ⊢
    simp [h]
  · simp only [List.get_eq_getElem] at h ⊢
    simp [h]

private abbrev Vertex (G : Network) := {v // v ∈ G.vertices}

private noncomputable def simpleNetwork (G : Network) (hG : G.Valid) : FlowsNetworks.MaxFlow.Network (Vertex G) where
  arcs := Finset.univ.filter (fun p : Vertex G × Vertex G => p.1 ≠ p.2)
  loopless := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  cap u v := weight G {u.1} {v.1}
  cap_nonneg := by
    intro p hp
    exact weight_nonneg G hG _ _

private lemma mem_simple_arcs (G : Network) (hG : G.Valid) (u v : Vertex G) :
    (u, v) ∈ (simpleNetwork G hG).arcs ↔ u ≠ v := by simp [simpleNetwork]

private lemma simple_arc_sum (G : Network) (hG : G.Valid)
    (P : Vertex G × Vertex G → Prop) [DecidablePred P] (g : Vertex G → Vertex G → ℝ) :
    (∑ p ∈ (simpleNetwork G hG).arcs.filter P, g p.1 p.2) =
      ∑ u : Vertex G, ∑ v : Vertex G, if u ≠ v ∧ P (u, v) then g u v else 0 := by
  classical
  simp only [simpleNetwork, Finset.filter_filter, Finset.sum_filter]
  rw [show (Finset.univ : Finset (Vertex G × Vertex G)) = Finset.univ ×ˢ Finset.univ by ext <;> simp]
  rw [Finset.sum_product]


/-! ## Integral greedy split of pair flows over parallel arcs -/

private noncomputable def capN (G : Network) (j : ℕ) : ℕ := Nat.floor (G.arcs.getD j default).capacity

private noncomputable def preS (G : Network) (u v k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    if (G.arcs.getD j default).tail = u ∧ (G.arcs.getD j default).head = v then capN G j else 0

private noncomputable def natF (G : Network) (f : Vertex G → Vertex G → ℝ) (u v : ℕ) : ℕ :=
  if h : u ∈ G.vertices ∧ v ∈ G.vertices then Nat.floor (f ⟨u, h.1⟩ ⟨v, h.2⟩) else 0

private noncomputable def splitN (G : Network) (f : Vertex G → Vertex G → ℝ) (i : ℕ) : ℕ :=
  if (G.arcs.getD i default).tail = (G.arcs.getD i default).head then 0 else
    min (natF G f (G.arcs.getD i default).tail (G.arcs.getD i default).head)
        (preS G (G.arcs.getD i default).tail (G.arcs.getD i default).head (i + 1)) -
    min (natF G f (G.arcs.getD i default).tail (G.arcs.getD i default).head)
        (preS G (G.arcs.getD i default).tail (G.arcs.getD i default).head i)

private lemma preS_succ (G : Network) (u v i : ℕ) :
    preS G u v (i + 1) = preS G u v i +
      if (G.arcs.getD i default).tail = u ∧ (G.arcs.getD i default).head = v then capN G i else 0 := by
  unfold preS; rw [Finset.sum_range_succ]

private lemma preS_mono (G : Network) (u v : ℕ) : Monotone (preS G u v) := by
  intro a b hab
  unfold preS
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma splitN_le_capN (G : Network) (f : Vertex G → Vertex G → ℝ) (i : ℕ) :
    splitN G f i ≤ capN G i := by
  unfold splitN
  split_ifs with h
  · exact Nat.zero_le _
  · rw [preS_succ, if_pos ⟨rfl, rfl⟩]
    omega

private lemma getD_get (G : Network) (i : Fin G.arcs.length) : G.arcs.getD i.1 default = G.arcs.get i := by
  rw [List.getD_eq_getElem _ _ i.isLt]; rfl

private lemma capN_cast (G : Network) (hint : ∀ e ∈ G.arcs, ∃ n : ℕ, e.capacity = n)
    (i : Fin G.arcs.length) : (capN G i.1 : ℝ) = (G.arcs.get i).capacity := by
  unfold capN
  rw [getD_get]
  obtain ⟨n, hn⟩ := hint _ (List.get_mem _ _)
  rw [hn, Nat.floor_natCast]

private lemma splitN_le_capacity (G : Network) (hint : ∀ e ∈ G.arcs, ∃ n : ℕ, e.capacity = n)
    (f : Vertex G → Vertex G → ℝ) (i : Fin G.arcs.length) :
    (splitN G f i.1 : ℝ) ≤ (G.arcs.get i).capacity := by
  rw [← capN_cast G hint i]
  exact_mod_cast splitN_le_capN G f i.1

private lemma fin_sum_range {M : Type} [AddCommMonoid M] (G : Network) (g : ℕ → M) :
    (∑ i : Fin G.arcs.length, g i.1) = ∑ i ∈ Finset.range G.arcs.length, g i :=
  Fin.sum_univ_eq_sum_range g _

private lemma preS_cast (G : Network) (hint : ∀ e ∈ G.arcs, ∃ n : ℕ, e.capacity = n) (u v : ℕ) :
    (preS G u v G.arcs.length : ℝ) = weight G {u} {v} := by
  rw [← pair_capacity_sum]
  unfold preS
  push_cast
  rw [← fin_sum_range G (fun j => if (G.arcs.getD j default).tail = u ∧
      (G.arcs.getD j default).head = v then ((capN G j : ℕ) : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [getD_get, capN_cast G hint i]

private lemma pair_splitN_sum (G : Network) (hG : G.Valid)
    (hint : ∀ e ∈ G.arcs, ∃ n : ℕ, e.capacity = n) (f : Vertex G → Vertex G → ℝ)
    (hsupp : FlowsNetworks.MaxFlow.SupportedOnArcs (simpleNetwork G hG) f)
    (hf0 : ∀ p ∈ (simpleNetwork G hG).arcs, 0 ≤ f p.1 p.2)
    (hfc : ∀ p ∈ (simpleNetwork G hG).arcs, f p.1 p.2 ≤ (simpleNetwork G hG).cap p.1 p.2)
    (hfint : ∀ p ∈ (simpleNetwork G hG).arcs, ∃ n : ℤ, f p.1 p.2 = n)
    (u v : Vertex G) :
    (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1 then
      (splitN G f i.1 : ℝ) else 0) = f u v := by
  classical
  -- cast the sum to ℕ and move to a range sum
  have hcast : (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1 then
      (splitN G f i.1 : ℝ) else 0) =
      ((∑ i ∈ Finset.range G.arcs.length, if (G.arcs.getD i default).tail = u.1 ∧
        (G.arcs.getD i default).head = v.1 then splitN G f i else 0 : ℕ) : ℝ) := by
    push_cast
    rw [← fin_sum_range G (fun j => if (G.arcs.getD j default).tail = u.1 ∧
      (G.arcs.getD j default).head = v.1 then ((splitN G f j : ℕ) : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [getD_get]
  rw [hcast]
  by_cases huv : u = v
  · subst v
    have hfu : f u u = 0 := by apply hsupp; simp [mem_simple_arcs]
    rw [hfu]
    have : (∑ i ∈ Finset.range G.arcs.length, if (G.arcs.getD i default).tail = u.1 ∧
        (G.arcs.getD i default).head = u.1 then splitN G f i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with h
      · unfold splitN; rw [if_pos (h.1.trans h.2.symm)]
      · rfl
    rw [this]; simp
  · have hmem : (u, v) ∈ (simpleNetwork G hG).arcs := (mem_simple_arcs G hG u v).2 huv
    set F := natF G f u.1 v.1 with hF
    have hFcast : (F : ℝ) = f u v := by
      obtain ⟨n, hn⟩ := hfint _ hmem
      have h0 := hf0 _ hmem
      simp only at hn h0
      have hn0 : 0 ≤ n := by exact_mod_cast hn ▸ h0
      have : f u v = ((n.toNat : ℕ) : ℝ) := by
        rw [hn]; exact_mod_cast (Int.toNat_of_nonneg hn0).symm
      rw [hF]; unfold natF
      rw [dif_pos ⟨u.2, v.2⟩]
      simp only [Subtype.coe_eta]
      rw [this, Nat.floor_natCast]
    have hFle : F ≤ preS G u.1 v.1 G.arcs.length := by
      have h1 := hfc _ hmem
      have h2 : (simpleNetwork G hG).cap u v = weight G {u.1} {v.1} := rfl
      simp only at h1
      rw [h2, ← preS_cast G hint, ← hFcast] at h1
      exact_mod_cast h1
    have hterm : ∀ i ∈ Finset.range G.arcs.length,
        (if (G.arcs.getD i default).tail = u.1 ∧ (G.arcs.getD i default).head = v.1 then
          splitN G f i else 0) =
        min F (preS G u.1 v.1 (i + 1)) - min F (preS G u.1 v.1 i) := by
      intro i _
      by_cases h : (G.arcs.getD i default).tail = u.1 ∧ (G.arcs.getD i default).head = v.1
      · rw [if_pos h]
        unfold splitN
        have hne : (G.arcs.getD i default).tail ≠ (G.arcs.getD i default).head := by
          rw [h.1, h.2]; exact fun h' => huv (Subtype.ext h')
        rw [if_neg hne, h.1, h.2]
      · rw [if_neg h, preS_succ, if_neg h]; simp
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_tsub (f := fun k => min F (preS G u.1 v.1 k))
        (fun a b hab => min_le_min_left F (preS_mono G u.1 v.1 hab))]
    simp only [preS, Finset.range_zero, Finset.sum_empty]
    have : min F (preS G u.1 v.1 G.arcs.length) = F := min_eq_left hFle
    unfold preS at this
    rw [this]
    simpa using hFcast

private lemma cutCapacity_eq (G : Network) (hG : G.Valid) (C : Finset (Vertex G)) :
    FlowsNetworks.MaxFlow.cutCapacity (simpleNetwork G hG) C =
      ∑ u ∈ C, ∑ v ∈ Cᶜ, weight G {u.1} {v.1} := by
  classical
  unfold FlowsNetworks.MaxFlow.cutCapacity FlowsNetworks.MaxFlow.arcSum FlowsNetworks.MaxFlow.arcsBetween
  rw [simple_arc_sum]
  simp only [Prod.fst, Prod.snd, Finset.mem_compl]
  calc
    _ = ∑ u : Vertex G, if u ∈ C then (∑ v ∈ Cᶜ, weight G {u.1} {v.1}) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases huC : u ∈ C
      · rw [if_pos huC]
        calc
          _ = ∑ v ∈ Cᶜ, if u ≠ v ∧ u ∈ C ∧ v ∉ C then (simpleNetwork G hG).cap u v else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro v hv hvcomp
            have hvC : v ∈ C := by simpa using hvcomp
            simp [hvC]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvC : v ∉ C := by simpa using hv
            have huv : u ≠ v := by intro h; subst v; exact hvC huC
            simp [huC, hvC, huv, simpleNetwork]
      · simp [huC]
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

private noncomputable def arcPair (G : Network) (hG : G.Valid) (i : Fin G.arcs.length) : Vertex G × Vertex G :=
  (⟨(G.arcs.get i).tail, (hG _ (List.get_mem _ _)).1⟩,
   ⟨(G.arcs.get i).head, (hG _ (List.get_mem _ _)).2.1⟩)
private noncomputable def pairRawSum (G : Network) (q : Fin G.arcs.length → ℝ) (u v : Vertex G) : ℝ :=
  ∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1 then q i else 0
private lemma arcPair_eq (G : Network) (hG : G.Valid) (i : Fin G.arcs.length) (u v : Vertex G)
    (h : (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1) : arcPair G hG i = (u, v) := by
  simp only [List.get_eq_getElem] at h ⊢
  simp [arcPair, h]

private lemma raw_sum_partition (G : Network) (hG : G.Valid) (q : Fin G.arcs.length → ℝ) :
    (∑ i : Fin G.arcs.length, q i) = ∑ u : Vertex G, ∑ v : Vertex G, pairRawSum G q u v := by
  classical
  symm
  calc
    _ = ∑ p : Vertex G × Vertex G, ∑ i : Fin G.arcs.length, if arcPair G hG i = p then q i else 0 := by
      rw [show (Finset.univ : Finset (Vertex G × Vertex G)) = Finset.univ ×ˢ Finset.univ by ext <;> simp]
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro u hu
      apply Finset.sum_congr rfl; intro v hv
      unfold pairRawSum
      apply Finset.sum_congr rfl; intro i hi
      by_cases h : (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1
      · have hp := arcPair_eq G hG i u v h
        simp only [List.get_eq_getElem] at h ⊢
        simp [h, hp]
      · have hp : arcPair G hG i ≠ (u, v) := by
          intro hp
          apply h
          constructor
          · have he := congrArg (fun p : Vertex G × Vertex G => p.1.1) hp
            simpa [arcPair] using he
          · have he := congrArg (fun p : Vertex G × Vertex G => p.2.1) hp
            simpa [arcPair] using he
        simp only [List.get_eq_getElem] at h ⊢
        simp [h, hp]
    _ = ∑ p : Vertex G × Vertex G,
          ∑ i ∈ Finset.univ.filter (fun i : Fin G.arcs.length => arcPair G hG i = p), q i := by
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.sum_filter]
    _ = _ := Finset.sum_fiberwise Finset.univ (arcPair G hG) q

private lemma sum_pair_restrict (G : Network) (A B : Finset (Vertex G)) (g : Vertex G → Vertex G → ℝ) :
    (∑ u : Vertex G, ∑ v : Vertex G, if u ∈ A ∧ v ∈ B then g u v else 0) = ∑ u ∈ A, ∑ v ∈ B, g u v := by
  classical
  calc
    _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Vertex G × Vertex G => p.1 ∈ A ∧ p.2 ∈ B), g p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ p ∈ A ×ˢ B, g p.1 p.2 := by congr 1; ext p; simp
    _ = _ := Finset.sum_product ..

private lemma raw_sum_restrict (G : Network) (hG : G.Valid) (A B : Finset (Vertex G))
    (q : Fin G.arcs.length → ℝ) :
    (∑ i : Fin G.arcs.length, if (arcPair G hG i).1 ∈ A ∧ (arcPair G hG i).2 ∈ B then q i else 0) =
      ∑ u ∈ A, ∑ v ∈ B, pairRawSum G q u v := by
  classical
  rw [raw_sum_partition G hG]
  calc
    _ = ∑ u : Vertex G, ∑ v : Vertex G, if u ∈ A ∧ v ∈ B then pairRawSum G q u v else 0 := by
      apply Finset.sum_congr rfl; intro u hu
      apply Finset.sum_congr rfl; intro v hv
      by_cases huv : u ∈ A ∧ v ∈ B
      · simp only [if_pos huv]
        unfold pairRawSum
        apply Finset.sum_congr rfl; intro i hi
        by_cases h : (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1
        · have hp := arcPair_eq G hG i u v h
          simp only [List.get_eq_getElem] at h ⊢
          simp [h, hp, huv]
        · simp only [List.get_eq_getElem] at h ⊢
          simp [h]
      · simp only [if_neg huv]
        apply Finset.sum_eq_zero
        intro i hi
        by_cases h : (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = v.1
        · have hp := arcPair_eq G hG i u v h
          simp only [List.get_eq_getElem] at h ⊢
          simp [h, hp, huv]
        · simp only [List.get_eq_getElem] at h ⊢
          simp [h]
    _ = _ := sum_pair_restrict G A B _

private lemma pairRaw_out (G : Network) (hG : G.Valid) (f : Vertex G → Vertex G → ℝ)
    (sp : Fin G.arcs.length → ℝ)
    (hps : ∀ u v : Vertex G, (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧
      (G.arcs.get i).head = v.1 then sp i else 0) = f u v)
    (x u v : Vertex G) :
    pairRawSum G (fun i => if (G.arcs.get i).tail = x.1 then sp i else 0) u v =
      if u = x then f u v else 0 := by
  classical
  by_cases hu : u = x
  · subst u
    unfold pairRawSum
    calc
      _ = ∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = x.1 ∧ (G.arcs.get i).head = v.1 then
          sp i else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        by_cases ht : (G.arcs.get i).tail = x.1
        <;> simp only [List.get_eq_getElem] at ht ⊢ <;> simp [ht]
      _ = f x v := hps x v
      _ = if x = x then f x v else 0 := by simp
  · have hux : u.1 ≠ x.1 := fun h => hu (Subtype.ext h)
    rw [if_neg hu]
    unfold pairRawSum
    apply Finset.sum_eq_zero
    intro i hi
    simp only [List.get_eq_getElem]
    split_ifs with h1 h2
    · exact (hux (h1.1.symm.trans h2)).elim
    all_goals rfl

private lemma pairRaw_in (G : Network) (hG : G.Valid) (f : Vertex G → Vertex G → ℝ)
    (sp : Fin G.arcs.length → ℝ)
    (hps : ∀ u v : Vertex G, (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧
      (G.arcs.get i).head = v.1 then sp i else 0) = f u v)
    (x u v : Vertex G) :
    pairRawSum G (fun i => if (G.arcs.get i).head = x.1 then sp i else 0) u v =
      if v = x then f u v else 0 := by
  classical
  by_cases hv : v = x
  · subst v
    unfold pairRawSum
    calc
      _ = ∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧ (G.arcs.get i).head = x.1 then
          sp i else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        by_cases ht : (G.arcs.get i).head = x.1
        <;> simp only [List.get_eq_getElem] at ht ⊢ <;> simp [ht]
      _ = f u x := hps u x
      _ = if x = x then f u x else 0 := by simp
  · have hvx : v.1 ≠ x.1 := fun h => hv (Subtype.ext h)
    rw [if_neg hv]
    unfold pairRawSum
    apply Finset.sum_eq_zero
    intro i hi
    simp only [List.get_eq_getElem]
    split_ifs with h1 h2
    · exact (hvx (h1.2.symm.trans h2)).elim
    all_goals rfl

private lemma divergence_eq_net (G : Network) (hG : G.Valid) (f : Vertex G → Vertex G → ℝ)
    (flow : ℕ → ℝ) (sp : Fin G.arcs.length → ℝ) (hflow : ∀ i : Fin G.arcs.length, flow i = sp i)
    (hsupp : FlowsNetworks.MaxFlow.SupportedOnArcs (simpleNetwork G hG) f)
    (hps : ∀ u v : Vertex G, (∑ i : Fin G.arcs.length, if (G.arcs.get i).tail = u.1 ∧
      (G.arcs.get i).head = v.1 then sp i else 0) = f u v)
    (x : Vertex G) : divergence G flow x.1 = FlowsNetworks.MaxFlow.netFlowOut (simpleNetwork G hG) f x := by
  classical
  have hdiag : f x x = 0 := by apply hsupp; simp [mem_simple_arcs]
  unfold divergence Network.incidence
  simp_rw [hflow]
  rw [Finset.sum_sub_distrib, raw_sum_partition G hG, raw_sum_partition G hG]
  simp_rw [pairRaw_out G hG f sp hps, pairRaw_in G hG f sp hps]
  unfold FlowsNetworks.MaxFlow.netFlowOut
  rw [simple_arc_sum, simple_arc_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro u hu
    apply Finset.sum_congr rfl; intro v hv
    by_cases huv : u = v
    · subst v
      by_cases hux : u = x
      · subst u; simp [hdiag]
      · simp [hux]
    · simp [huv]
  · apply Finset.sum_congr rfl; intro u hu
    apply Finset.sum_congr rfl; intro v hv
    by_cases huv : u = v
    · subst v
      by_cases hux : u = x
      · subst u; simp [hdiag]
      · simp [hux]
    · simp [huv]

private lemma mem_image_val {G : Network} (C : Finset (Vertex G)) (v : Vertex G) : v.1 ∈ C.image Subtype.val ↔ v ∈ C := by
  constructor
  · intro hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
    have h : u = v := Subtype.ext huv
    simpa [h] using hu
  · intro hv
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

private lemma cut_outside (G : Network) (hG : G.Valid) (C : Finset (Vertex G)) :
    cut G (G.vertices \ C.image Subtype.val) = FlowsNetworks.MaxFlow.cutCapacity (simpleNetwork G hG) C := by
  classical
  have hsub : C.image Subtype.val ⊆ G.vertices := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact u.property
  have hsource : G.vertices \ (G.vertices \ C.image Subtype.val) = C.image Subtype.val := by
    ext v
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, hn⟩
      by_contra hvC
      exact hn ⟨hv, hvC⟩
    · intro hv
      exact ⟨hsub hv, by simp [hsub hv, hv]⟩
  rw [cut, hsource, weight_eq_sum]
  calc
    _ = ∑ i : Fin G.arcs.length, if (arcPair G hG i).1 ∈ C ∧ (arcPair G hG i).2 ∈ Cᶜ then
          (G.arcs.get i).capacity else 0 := by
      apply Finset.sum_congr rfl; intro i hi
      have he := hG _ (List.get_mem G.arcs i)
      change (if (arcPair G hG i).1.1 ∈ C.image Subtype.val ∧
        (arcPair G hG i).2.1 ∈ G.vertices \ C.image Subtype.val then (G.arcs.get i).capacity else 0) = _
      simp only [mem_image_val]
      simp only [List.get_eq_getElem] at he ⊢
      simp [Finset.mem_sdiff, he.2.1]
    _ = ∑ u ∈ C, ∑ v ∈ Cᶜ, pairRawSum G (fun i => (G.arcs.get i).capacity) u v := raw_sum_restrict G hG C Cᶜ _
    _ = ∑ u ∈ C, ∑ v ∈ Cᶜ, weight G {u.1} {v.1} := by
      apply Finset.sum_congr rfl; intro u hu
      apply Finset.sum_congr rfl; intro v hv
      exact pair_capacity_sum G u.1 v.1
    _ = _ := (cutCapacity_eq G hG C).symm


private lemma weight_nat_aux (l : List Arc) (hint : ∀ e ∈ l, ∃ n : ℕ, e.capacity = n)
    (A C : Finset ℕ) : ∃ n : ℕ,
      (l.map fun e => if e.tail ∈ A ∧ e.head ∈ C then e.capacity else 0).sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih (fun e he => hint e (List.mem_cons_of_mem _ he))
    obtain ⟨c, hc⟩ := hint a List.mem_cons_self
    refine ⟨(if a.tail ∈ A ∧ a.head ∈ C then c else 0) + n, ?_⟩
    simp only [List.map_cons, List.sum_cons, hn, hc]
    split_ifs <;> push_cast <;> ring

private lemma ofFn_getD_nat {n : ℕ} (g : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn g).getD i 0 = g ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

lemma exists_word_answer (Q : IntegerQuery) (hQ : Q.Valid) : ∃ A : IntegerAnswer, A.Correct Q := by
  classical
  obtain ⟨⟨_, hQa⟩, hsn, htn, hst⟩ := hQ
  set G : Network := Q.graph.network with hGdef
  have hG : G.Valid := by
    intro e he
    simp only [hGdef, IntegerInput.network, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨h1, h2⟩ := hQa a ha
    exact ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2, Nat.cast_nonneg _⟩
  have hint : ∀ e ∈ G.arcs, ∃ n : ℕ, e.capacity = n := by
    intro e he
    simp only [hGdef, IntegerInput.network, List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact ⟨a.capacity, rfl⟩
  have hs : Q.source ∈ G.vertices := by simp [hGdef, IntegerInput.network, hsn]
  have ht : Q.sink ∈ G.vertices := by simp [hGdef, IntegerInput.network, htn]
  have hlen : G.arcs.length = Q.graph.arcs.length := by simp [hGdef, IntegerInput.network]
  let r : Vertex G := ⟨Q.source, hs⟩
  let z : Vertex G := ⟨Q.sink, ht⟩
  have hrz : r ≠ z := fun h => hst (congrArg Subtype.val h)
  obtain ⟨val, ⟨⟨f0, hf0⟩, hmax⟩, ⟨⟨C, hrC, hzC, hval⟩, _⟩⟩ :=
    FlowsNetworks.MaxFlow.max_flow_min_cut (simpleNetwork G hG) r z hrz
  have hcapint : ∀ p ∈ (simpleNetwork G hG).arcs, ∃ n : ℤ, (simpleNetwork G hG).cap p.1 p.2 = n := by
    intro p _
    obtain ⟨n, hn⟩ := weight_nat_aux G.arcs hint {p.1.1} {p.2.1}
    exact ⟨n, by change weight G {p.1.1} {p.2.1} = _; unfold weight; rw [hn]; simp⟩
  obtain ⟨f, ⟨v', hf, hfmax⟩, hfint⟩ :=
    FlowsNetworks.MaxFlow.integrity_theorem (simpleNetwork G hG) r z hrz hcapint
  have hv' : v' = val := le_antisymm (hmax ⟨f, hf⟩) (hfmax f0 val hf0)
  let flowList : List ℕ := List.ofFn (fun i : Fin G.arcs.length => splitN G f i.1)
  let X : Finset ℕ := G.vertices \ C.image Subtype.val
  have hget : ∀ i : Fin G.arcs.length, ((flowList.getD i 0 : ℕ) : ℝ) = (splitN G f i.1 : ℝ) := by
    intro i
    simp only [flowList]
    rw [ofFn_getD_nat _ _ i.isLt]
  have hps := pair_splitN_sum G hG hint f hf.1 hf.2.1 hf.2.2.1 hfint
  have hzX : Q.sink ∈ X := Finset.mem_sdiff.mpr ⟨ht, (mem_image_val C z).not.mpr hzC⟩
  have hrX : Q.source ∉ X := by
    intro h
    apply (Finset.mem_sdiff.mp h).2
    exact Finset.mem_image.mpr ⟨r, hrC, rfl⟩
  refine ⟨⟨flowList, X⟩, by simp [flowList, hlen], hG, hs, ht, hst,
    ⟨⟨Finset.sdiff_subset, ⟨Q.sink, hzX⟩, hrX⟩, hzX⟩, ?_, ?_, ?_⟩
  · intro i hi
    let j : Fin G.arcs.length := ⟨i, hi⟩
    have hj : ((flowList.getD i 0 : ℕ) : ℝ) = (splitN G f j.1 : ℝ) := hget j
    show 0 ≤ ((flowList.getD i 0 : ℕ) : ℝ) ∧ ((flowList.getD i 0 : ℕ) : ℝ) ≤ G.arcs[i]!.capacity
    rw [hj]
    have hbang : G.arcs[i]! = G.arcs[i] := getElem!_pos G.arcs i hi
    exact ⟨Nat.cast_nonneg _, by rw [hbang]; exact splitN_le_capacity G hint f j⟩
  · intro v hv hvr hvz
    let x : Vertex G := ⟨v, hv⟩
    have hxr : x ≠ r := fun h => hvr (congrArg Subtype.val h)
    have hxz : x ≠ z := fun h => hvz (congrArg Subtype.val h)
    show divergence G (fun i => ((flowList.getD i 0 : ℕ) : ℝ)) x.1 = 0
    rw [divergence_eq_net G hG f _ (fun i => (splitN G f i.1 : ℝ)) hget hf.1 hps x]
    exact hf.2.2.2.2.2 x hxr hxz
  · show divergence G (fun i => ((flowList.getD i 0 : ℕ) : ℝ)) r.1 = cut G X
    calc
      _ = FlowsNetworks.MaxFlow.netFlowOut (simpleNetwork G hG) f r :=
        divergence_eq_net G hG f _ (fun i => (splitN G f i.1 : ℝ)) hget hf.1 hps r
      _ = v' := hf.2.2.2.1
      _ = val := hv'
      _ = FlowsNetworks.MaxFlow.cutCapacity (simpleNetwork G hG) C := hval
      _ = cut G X := (cut_outside G hG C).symm

end ChenCapacityTerminals.Exact

theorem solution : ∃ O, ChenCapacityTerminals.Exact.LawfulWordOracle O := by
  classical
  let O : IntegerQuery → IntegerAnswer := fun Q => if hQ : Q.Valid then
    Classical.choose (ChenCapacityTerminals.Exact.exists_word_answer Q hQ) else ⟨[], ∅⟩
  refine ⟨O, ?_⟩
  intro Q hQ
  simpa [O, hQ] using Classical.choose_spec (ChenCapacityTerminals.Exact.exists_word_answer Q hQ)
