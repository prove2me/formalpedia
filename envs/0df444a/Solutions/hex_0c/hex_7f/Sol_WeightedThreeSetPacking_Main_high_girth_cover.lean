-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.high_girth_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:27:31.498846+00:00
-- url     : https://prove2.me/submissions/ba52c21d-ab5d-4d06-b647-9ecaa5059aa6

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover

open WeightedThreeSetPacking.Main

namespace T48Cov

open SimpleGraph

/-- A walk is non-backtracking if it never returns to the vertex visited two steps earlier. -/
def NB {V : Type} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) : Prop :=
  ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)

lemma NB_tail {V : Type} {G : SimpleGraph V} {u x v : V} (h : G.Adj u x) (p : G.Walk x v)
    (hn : NB (Walk.cons h p)) : NB p := by
  intro i hi
  have := hn (i + 1) (by simp [Walk.length_cons]; omega)
  rw [show i + 1 + 2 = (i + 2) + 1 by omega, Walk.getVert_cons_succ, Walk.getVert_cons_succ] at this
  exact this

/-- In a forest, a non-backtracking walk is a path. -/
lemma isPath_of_NB {V : Type} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsAcyclic) {u v : V} (w : G.Walk u v)
    (hn : NB w) : w.IsPath := by
  induction w with
  | nil => exact Walk.IsPath.nil
  | @cons u x v h p ih =>
    have hp := ih (NB_tail h p hn)
    rw [Walk.cons_isPath_iff]
    refine ⟨hp, fun hu => ?_⟩
    cases p with
    | nil =>
      simp at hu
      exact G.irrefl (hu ▸ h)
    | @cons _ y _ h' q =>
      have hux : u ≠ x := G.ne_of_adj h
      have huq : u ∈ q.support := by
        rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with h1 | h1
        · exact absurd h1 hux
        · exact h1
      have hpq := (Walk.cons_isPath_iff h' q).1 hp
      have hP1 : (Walk.cons h' (q.takeUntil u huq)).IsPath := by
        rw [Walk.cons_isPath_iff]
        exact ⟨hpq.1.takeUntil huq, fun hx => hpq.2 (q.support_takeUntil_subset_support huq hx)⟩
      have hP2 : (Walk.cons h.symm Walk.nil : G.Walk x u).IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨Walk.IsPath.nil, ?_⟩
        simp only [Walk.support_nil, List.mem_singleton]
        exact G.ne_of_adj h.symm
      have heq := (isAcyclic_iff_subsingleton_path.1 hG x u).elim ⟨_, hP1⟩ ⟨_, hP2⟩
      have hy := congrArg (fun P : G.Path x u => P.1.getVert 1) heq
      simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hy
      have h0 := hn 0 (by simp [Walk.length_cons])
      simp only [Walk.getVert_zero, zero_add, Walk.getVert_cons_succ] at h0
      exact h0 hy.symm

lemma not_acyclic_of_NB {V : Type} [DecidableEq V] {G : SimpleGraph V} {u : V} (w : G.Walk u u) (hn : NB w)
    (hl : 0 < w.length) : ¬ G.IsAcyclic := by
  intro hG
  have := isPath_of_NB hG w hn
  have h0 := Walk.isPath_iff_nil.1 this
  rw [← Walk.length_eq_zero_iff] at h0
  omega

lemma getVert_transfer {V : Type} {G : SimpleGraph V} (H : SimpleGraph V) {u v : V} (p : G.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (i : ℕ) :
    (p.transfer H hp).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil => simp [Walk.transfer]
  | cons h q ih =>
    cases i with
    | zero => simp [Walk.transfer]
    | succ i =>
      simp only [Walk.transfer]
      exact ih _ i

lemma sum_single_apply {α : Type} [DecidableEq α] (l : List α) (e : α) :
    (l.map (fun e' => (Pi.single e' (1 : ZMod 2) : α → ZMod 2))).sum e = (l.count e : ZMod 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons]
    rcases eq_or_ne a e with rfl | hne
    · simp [add_comm]
    · simp [hne.symm, hne]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `ℤ/2`-homology cover of a graph: vertex `(v, g)`, and an edge `uv` lifts to
`(u, g) ~ (v, g + 1_{uv})`. -/
def cg (G : SimpleGraph V) : SimpleGraph (V × (Sym2 V → ZMod 2)) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 + Pi.single s(x.1, y.1) 1
  symm := by
    constructor
    intro x y ⟨h, he⟩
    refine ⟨h.symm, ?_⟩
    rw [he, Sym2.eq_swap]
    ext i
    simp only [Pi.add_apply]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  loopless := ⟨fun x h => G.irrefl h.1⟩

def proj (G : SimpleGraph V) : cg G →g G := ⟨Prod.fst, fun h => h.1⟩

@[simp] lemma proj_apply (G : SimpleGraph V) (x : V × (Sym2 V → ZMod 2)) : proj G x = x.1 := rfl

lemma volt {G : SimpleGraph V} {x y : V × (Sym2 V → ZMod 2)} (c : (cg G).Walk x y) :
    y.2 = x.2 + ((c.map (proj G)).edges.map (fun e => (Pi.single e (1 : ZMod 2) : Sym2 V → ZMod 2))).sum := by
  induction c with
  | nil => simp
  | cons h p ih =>
    rw [Walk.map_cons, Walk.edges_cons, List.map_cons, List.sum_cons, ih, h.2]
    simp only [proj_apply]
    rw [add_assoc]

/-- The homology cover at least doubles the (extended) girth. -/
lemma girth_double (G : SimpleGraph V) : 2 * G.egirth ≤ (cg G).egirth := by
  rw [le_egirth]
  intro a c hc
  set w := c.map (proj G) with hw
  have hv := volt c
  have hsum : (w.edges.map (fun e => (Pi.single e (1 : ZMod 2) : Sym2 V → ZMod 2))).sum = 0 := by
    have h' : a.2 + (w.edges.map (fun e => (Pi.single e (1 : ZMod 2) : Sym2 V → ZMod 2))).sum
        = a.2 + 0 := by rw [add_zero]; exact hv.symm
    exact add_left_cancel h'
  have hcount : ∀ e ∈ w.edges, 2 ≤ w.edges.count e := by
    intro e he
    have h1 : 0 < w.edges.count e := List.count_pos_iff.2 he
    have h2 : (w.edges.count e : ZMod 2) = 0 := by
      rw [← sum_single_apply, hsum]; rfl
    rw [ZMod.natCast_eq_zero_iff] at h2
    omega
  have hNB : NB w := by
    intro i hi
    rw [hw, Walk.length_map] at hi
    intro heq
    rw [hw, Walk.getVert_map, Walk.getVert_map] at heq
    simp only [proj_apply] at heq
    have h1 : (cg G).Adj (c.getVert i) (c.getVert (i + 1)) := c.adj_getVert_succ (by omega)
    have h2 : (cg G).Adj (c.getVert (i + 1)) (c.getVert (i + 1 + 1)) :=
      c.adj_getVert_succ (by omega)
    have hx : c.getVert i = c.getVert (i + 2) := by
      refine Prod.ext heq ?_
      have e1 := h1.symm.2
      have e2 := h2.2
      rw [e1, show i + 2 = i + 1 + 1 by omega, e2, heq]
    have h3 := hc.three_le_length
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := hc.getVert_injOn' (show 0 ≤ c.length - 1 by omega)
        (show 0 + 2 ≤ c.length - 1 by omega) hx
      omega
    · have := hc.getVert_injOn (show 1 ≤ i ∧ i ≤ c.length by omega)
        (show 1 ≤ i + 2 ∧ i + 2 ≤ c.length by omega) hx
      omega
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ w.edges}
  have hHe : ∀ e ∈ w.edges, e ∈ H.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨he, ?_⟩
    rw [Sym2.mem_diagSet]
    exact G.not_isDiag_of_mem_edgeSet (w.edges_subset_edgeSet he)
  have hNB' : NB (w.transfer H hHe) := by
    intro i hi
    rw [Walk.length_transfer] at hi
    rw [getVert_transfer, getVert_transfer]
    exact hNB i hi
  have h3 := hc.three_le_length
  have hlen : 0 < (w.transfer H hHe).length := by
    rw [Walk.length_transfer, hw, Walk.length_map]; omega
  have hnac := not_acyclic_of_NB _ hNB' hlen
  simp only [IsAcyclic, not_forall, not_not] at hnac
  obtain ⟨b, d, hd⟩ := hnac
  have hdG : ∀ e ∈ d.edges, e ∈ G.edgeSet := by
    intro e he
    have := d.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact w.edges_subset_edgeSet this.1
  have hg := egirth_le_length (hd.transfer hdG)
  rw [Walk.length_transfer] at hg
  have hdl : d.length ≤ w.edges.toFinset.card := by
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hd.edges_nodup]
    apply Finset.card_le_card
    intro e he
    rw [List.mem_toFinset] at he ⊢
    have := d.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  have hwl : 2 * w.edges.toFinset.card ≤ w.length := by
    have hs := Multiset.toFinset_sum_count_eq (w.edges : Multiset (Sym2 V))
    have hcoe : (↑w.edges : Multiset (Sym2 V)).toFinset = w.edges.toFinset := rfl
    simp only [hcoe, Multiset.coe_count, Multiset.coe_card, Walk.length_edges] at hs
    rw [← hs]
    have := Finset.card_nsmul_le_sum w.edges.toFinset (fun e => w.edges.count e) 2
      (fun e he => hcount e (List.mem_toFinset.1 he))
    simp only [smul_eq_mul] at this
    linarith
  have hwc : w.length = c.length := by rw [hw, Walk.length_map]
  calc 2 * G.egirth ≤ 2 * (d.length : ℕ∞) := by gcongr
    _ = ((2 * d.length : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (c.length : ℕ∞) := by exact_mod_cast (by omega : 2 * d.length ≤ c.length)

/-- The homology cover of an analysis: everything pulled back along the first projection. -/
noncomputable def coverA (D : Analysis V) : Analysis (V × (Sym2 V → ZMod 2)) where
  graph := cg D.graph
  w x := D.w x.1
  A := Finset.univ.filter (fun x => x.1 ∈ D.A)
  O := Finset.univ.filter (fun x => x.1 ∈ D.O)
  center := id
  threshold := D.threshold
  cutoff := D.cutoff

lemma coverA_sheet (D : Analysis V) :
    SheetCover D (coverA D) Prod.fst (Fintype.card (Sym2 V → ZMod 2)) := by
  refine ⟨Fintype.card_pos, ?_, fun x => rfl, fun x => by simp [coverA],
    fun x => by simp [coverA], ?_⟩
  · intro v
    have : (Finset.univ.filter fun x : V × (Sym2 V → ZMod 2) => x.1 = v) =
        ({v} : Finset V) ×ˢ (Finset.univ : Finset (Sym2 V → ZMod 2)) := by
      ext ⟨a, g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]
  · intro x
    refine ⟨fun y hy => hy.1, ?_, ?_⟩
    · intro y hy z hz hyz
      exact Prod.ext hyz (by rw [hy.2, hz.2, hyz])
    · intro v hv
      exact ⟨(v, x.2 + Pi.single s(x.1, v) 1), ⟨hv, rfl⟩, rfl⟩

lemma sheet_trans {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (D : Analysis V) (E : Analysis W) (F : Analysis X) (p : W → V) (q : X → W) (M N : ℕ)
    (h1 : SheetCover D E p M) (h2 : SheetCover E F q N) : SheetCover D F (p ∘ q) (M * N) := by
  obtain ⟨hM, hf1, hw1, hA1, hO1, hb1⟩ := h1
  obtain ⟨hN, hf2, hw2, hA2, hO2, hb2⟩ := h2
  refine ⟨Nat.mul_pos hM hN, ?_, fun x => by simp [hw1, hw2], fun x => by simp [hA1, hA2],
    fun x => by simp [hO1, hO2], fun z => (hb1 (q z)).comp (hb2 z)⟩
  intro v
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ.filter fun y => p y = v)]
  · rw [Finset.sum_congr rfl (g := fun _ => N), Finset.sum_const, hf1 v, smul_eq_mul]
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [← hf2 y]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hy.2, h⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Function.comp] at hx ⊢
    exact hx

lemma sheet_id (D : Analysis V) : SheetCover D D id 1 := by
  refine ⟨one_pos, ?_, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun x => Set.bijOn_id _⟩
  intro v
  rw [Finset.card_eq_one]
  exact ⟨v, by ext; simp⟩

lemma iter (D : Analysis V) (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : Analysis W) (p : W → V) (M : ℕ),
      SheetCover D E p M ∧ (2 ^ k : ℕ∞) * D.graph.egirth ≤ E.graph.egirth := by
  induction k with
  | zero => exact ⟨V, inferInstance, inferInstance, D, id, 1, sheet_id D, by simp⟩
  | succ k ih =>
    obtain ⟨W, iF, iD, E, p, M, hc, hg⟩ := ih
    refine ⟨W × (Sym2 W → ZMod 2), inferInstance, inferInstance, coverA E, p ∘ Prod.fst,
      M * Fintype.card (Sym2 W → ZMod 2),
      sheet_trans D E (coverA E) p Prod.fst M _ hc (coverA_sheet E), ?_⟩
    calc (2 ^ (k + 1) : ℕ∞) * D.graph.egirth = 2 * ((2 ^ k) * D.graph.egirth) := by ring
      _ ≤ 2 * E.graph.egirth := by gcongr
      _ ≤ (coverA E).graph.egirth := girth_double E.graph

end T48Cov

theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V) (γ : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : Analysis W) (p : W → V) (M : ℕ),
      SheetCover D E p M ∧ (γ : ℕ∞) < E.graph.egirth := by
  obtain ⟨W, iF, iD, E, p, M, hc, hg⟩ := T48Cov.iter D γ
  refine ⟨W, iF, iD, E, p, M, hc, lt_of_lt_of_le ?_ hg⟩
  have h3 := D.graph.three_le_egirth
  have hlt : γ < 2 ^ γ := Nat.lt_two_pow_self
  calc (γ : ℕ∞) < ((2 ^ γ * 3 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : γ < 2 ^ γ * 3)
    _ = (2 ^ γ : ℕ∞) * 3 := by push_cast; ring
    _ ≤ (2 ^ γ : ℕ∞) * D.graph.egirth := by gcongr
