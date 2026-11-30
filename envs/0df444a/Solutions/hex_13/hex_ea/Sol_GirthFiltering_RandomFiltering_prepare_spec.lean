-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.prepare_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:21:12.489469+00:00
-- url     : https://prove2.me/submissions/79fe1888-cd5f-4e73-a687-3fecc623719e

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
import Theorems.hex_8e.hex_4a.Thm_GirthFiltering_RandomFiltering_analyze_spec
import Theorems.hex_e5.hex_0e.Thm_GirthFiltering_RandomFiltering_contract_cyclic_iff
import Theorems.hex_3f.hex_19.Thm_GirthFiltering_RandomFiltering_findThreshold_spec
import Theorems.hex_b5.hex_c6.Thm_GirthFiltering_RandomFiltering_edgeList_bridge
open scoped ENNReal

namespace GirthFiltering.RandomFiltering.PrepAux

open GirthFiltering.RandomFiltering

/-- Deterministic run: value `v`, cost `c`, from any counter. -/
def Runs {α : Type} (p : Charged α) (v : α) (c : ℕ) : Prop := ∀ n, p.run n = (v, n + c)

theorem Runs.ca {α : Type} {p : Charged α} {v : α} {c : ℕ} (h : Runs p v c) : CostAdditive p := by
  intro n; rw [h n]; simp [runCharged, h 0]

theorem Runs.run {α : Type} {p : Charged α} {v : α} {c : ℕ} (h : Runs p v c) :
    runCharged p = (v, c) := by simp [runCharged, h 0]

theorem CostAdditive.runs {α : Type} {p : Charged α} (h : CostAdditive p) :
    Runs p (runCharged p).1 (runCharged p).2 := h

theorem runs_pure {α : Type} (a : α) : Runs (pure a : Charged α) a 0 := by
  intro n; rfl

theorem runs_tick : Runs tick () 1 := by intro n; rfl

theorem runs_bind {α β : Type} {p : Charged α} {f : α → Charged β} {a : α} {b : β} {c d : ℕ}
    (hp : Runs p a c) (hf : Runs (f a) b d) : Runs (p >>= f) b (c + d) := by
  intro n
  have h1 : (p >>= f).run n = (f (p.run n).1).run (p.run n).2 := rfl
  rw [h1, hp n]; simp only; rw [hf]; simp [Nat.add_assoc]

theorem runs_bind' {α β : Type} {p : Charged α} {f : α → Charged β} {a : α} {b : β} {c d e : ℕ}
    (hp : Runs p a c) (hf : Runs (f a) b d) (he : c + d = e) : Runs (p >>= f) b e :=
  he ▸ runs_bind hp hf

theorem runs_cLength {α : Type} (l : List α) : Runs (cLength l) l.length (l.length + 1) := by
  induction l with
  | nil => rw [cLength]; exact runs_bind' runs_tick (runs_pure _) rfl
  | cons x xs ih =>
    rw [cLength]
    exact runs_bind' runs_tick (runs_bind' ih (runs_pure _) rfl) (by simp; omega)

theorem runs_cMap {α β : Type} {f : α → Charged β} {g : α → β} {k : ℕ}
    (hf : ∀ x, Runs (f x) (g x) k) (l : List α) :
    Runs (cMap f l) (l.map g) ((k + 1) * l.length + 1) := by
  induction l with
  | nil => rw [cMap]; exact runs_bind' runs_tick (runs_pure _) rfl
  | cons x xs ih =>
    rw [cMap]
    exact runs_bind' runs_tick (runs_bind' (hf x) (runs_bind' ih (runs_pure _) rfl) rfl)
      (by simp; ring)

theorem runs_cFinAux {α : Type} (n : ℕ) (f : Fin n → Charged α) (g : Fin n → α) (k : ℕ)
    (hf : ∀ j, Runs (f j) (g j) k) :
    ∀ fuel i (h : i + fuel = n),
      Runs (cFinAux n f fuel i) (List.ofFn (fun j : Fin fuel => g ⟨i + j, by omega⟩))
        ((k + 1) * fuel + 1) := by
  intro fuel
  induction fuel with
  | zero => intro i h; rw [cFinAux]; exact runs_bind' runs_tick (runs_pure _) rfl
  | succ fuel ih =>
    intro i h
    rw [cFinAux]
    have hi : i < n := by omega
    have hv : (List.ofFn (fun j : Fin (fuel + 1) => g ⟨i + j, by omega⟩)) =
        g ⟨i, hi⟩ :: List.ofFn (fun j : Fin fuel => g ⟨i + 1 + j, by omega⟩) := by
      simp only [List.ofFn_succ]
      congr 1
      apply List.ofFn_inj.mpr
      funext j; congr 1; ext; simp; omega
    rw [hv]
    refine runs_bind' (d := k + ((k + 1) * fuel + 1)) runs_tick ?_ (by ring)
    simp only [dif_pos hi]
    exact runs_bind' (hf ⟨i, hi⟩) (runs_bind' (ih (i + 1) (by omega)) (runs_pure _) rfl) rfl

theorem runs_cOfFn {α : Type} {n : ℕ} (f : Fin n → Charged α) (g : Fin n → α) (k : ℕ)
    (hf : ∀ j, Runs (f j) (g j) k) :
    Runs (cOfFn f) (List.ofFn g) ((k + 1) * n + 1) := by
  have := runs_cFinAux n f g k hf n 0 (by omega)
  unfold cOfFn
  convert this using 2
  funext j; congr 1; ext; simp

theorem runs_splitZero (l : List ActiveEdge) :
    Runs (splitZero l) (l.filter (fun e => decide (e.weight = 0)),
      l.filter (fun e => !decide (e.weight = 0))) (l.length + 1) := by
  induction l with
  | nil => rw [splitZero]; exact runs_bind' runs_tick (runs_pure _) rfl
  | cons x xs ih =>
    rw [splitZero]
    refine runs_bind' (d := xs.length + 1) runs_tick (runs_bind' (d := 0) ih ?_ rfl) (by simp; omega)
    by_cases hx : x.weight = 0
    · simp only [hx, if_true]
      convert runs_pure _ using 2 <;> simp [hx]
    · simp only [hx, if_false]
      convert runs_pure _ using 2 <;> simp [hx]

/-- The input record of edge `e` with label `X e`. -/
def rec (G : WeightedGraph) (X : Fin G.q → ℝ) (e : Fin G.q) : ActiveEdge :=
  ⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩

theorem runs_loadEdges (G : WeightedGraph) :
    Runs (loadEdges G) ((List.finRange G.q).map (rec G (fun _ => 0))) (2 * G.q + 1) := by
  have := runs_cOfFn (fun e : Fin G.q => (do
      tick
      return (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, 0⟩ : ActiveEdge) : Charged ActiveEdge))
    (rec G (fun _ => 0)) 1 (fun j => runs_bind' runs_tick (runs_pure _) rfl)
  rw [List.ofFn_eq_map] at this
  unfold loadEdges
  convert this using 1

theorem get_recList (G : WeightedGraph) (X : Fin G.q → ℝ)
    (j : Fin ((List.finRange G.q).map (rec G X)).length) :
    ((List.finRange G.q).map (rec G X)).get j = rec G X ⟨j.val, by simpa using j.isLt⟩ := by
  simp

theorem mem_recList {G : WeightedGraph} {X : Fin G.q → ℝ} {e : ActiveEdge} :
    e ∈ (List.finRange G.q).map (rec G X) ↔ ∃ i, rec G X i = e := by
  simp

/-- A list cycle of the input records is a graph cycle with the same weight. -/
theorem cycle_of_listCycle (G : WeightedGraph) (X : Fin G.q → ℝ)
    (D : ListCycle ((List.finRange G.q).map (rec G X))) :
    ∃ C : Cycle G, cycleWeight C = listWeight (cycleEdges D) := by
  have hlen : ((List.finRange G.q).map (rec G X)).length = G.q := by simp
  have hv : ∀ i, D.vertex i < G.n := by
    intro i
    have h := D.incident i
    rw [get_recList] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [← h1]; exact (G.tail _).isLt
    · rw [← h1]; exact (G.head _).isLt
  refine ⟨Cycle.mk D.length D.positive (fun i => ⟨D.vertex i, hv i⟩)
      (fun i => Fin.cast hlen (D.edge i)) ?_ ?_ ?_, ?_⟩
  · intro a b h
    exact D.vertices_distinct (by simpa using congrArg Fin.val h)
  · intro a b h
    exact D.edges_distinct (by simpa [Fin.ext_iff] using h)
  · intro i
    have h := D.incident i
    rw [get_recList] at h
    simp only [rec, ActiveEdge.Joins] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Fin.ext h1, Fin.ext h2⟩
    · right; exact ⟨Fin.ext h1, Fin.ext h2⟩
  · simp only [cycleWeight, listWeight, cycleEdges, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    simp [rec]
    rfl

theorem girth_eq_top_iff (G : WeightedGraph) : girth G = ⊤ ↔ IsEmpty (Cycle G) := by
  unfold girth
  rw [iInf_eq_top]
  constructor
  · intro h; exact ⟨fun C => ENNReal.ofReal_ne_top (h C)⟩
  · intro h C; exact (h.false C).elim

theorem cycleWeight_nonneg {G : WeightedGraph} (hW : VehicleRoutingSurvey.Routing.Nonnegative G)
    (C : Cycle G) : 0 ≤ cycleWeight C :=
  Finset.sum_nonneg (fun i _ => hW _)

theorem girth_eq_zero_iff (G : WeightedGraph) (hW : VehicleRoutingSurvey.Routing.Nonnegative G) :
    girth G = 0 ↔ ∃ C : Cycle G, ∀ i, G.weight (C.edge i) = 0 := by
  constructor
  · intro h0
    by_contra hno
    push Not at hno
    have hne : girth G ≠ ⊤ := by rw [h0]; exact ENNReal.zero_ne_top
    rw [Ne, girth_eq_top_iff, not_isEmpty_iff] at hne
    obtain ⟨C0⟩ := hne
    obtain ⟨i0, hi0⟩ := hno C0
    set S := Finset.univ.filter (fun e : Fin G.q => 0 < G.weight e) with hS
    have hSne : S.Nonempty := ⟨C0.edge i0, by
      simp [hS]; exact lt_of_le_of_ne (hW _) (Ne.symm hi0)⟩
    set ε := S.inf' hSne G.weight with hε
    have hεpos : 0 < ε := by
      rw [hε, Finset.lt_inf'_iff]; intro e he; simpa [hS] using he
    have hle : ENNReal.ofReal ε ≤ girth G := by
      unfold girth
      refine le_iInf (fun C => ENNReal.ofReal_le_ofReal ?_)
      obtain ⟨i, hi⟩ := hno C
      have hpos : 0 < G.weight (C.edge i) := lt_of_le_of_ne (hW _) (Ne.symm hi)
      calc ε ≤ G.weight (C.edge i) := Finset.inf'_le _ (by simp [hS, hpos])
        _ ≤ cycleWeight C := by
          unfold cycleWeight
          exact Finset.single_le_sum (f := fun j => G.weight (C.edge j))
            (fun j _ => hW _) (Finset.mem_univ i)
    rw [h0] at hle
    have := ENNReal.ofReal_pos.mpr hεpos
    exact absurd hle (not_le.mpr this)
  · rintro ⟨C, hC⟩
    apply le_antisymm _ bot_le
    unfold girth
    refine iInf_le_of_le C ?_
    simp [cycleWeight, hC]

/-- Transfer a cycle between lists of the same length with the same joins. -/
def cycleTransfer {L₁ L₂ : List ActiveEdge} (h : L₁.length = L₂.length)
    (hj : ∀ (i : Fin L₁.length) (a b : ℕ), (L₁.get i).Joins a b → (L₂.get (Fin.cast h i)).Joins a b)
    (C : ListCycle L₁) : ListCycle L₂ :=
  ListCycle.mk C.length C.positive C.vertex (fun i => Fin.cast h (C.edge i))
    C.vertices_distinct (fun a b hab => C.edges_distinct (by simpa [Fin.ext_iff] using hab))
    (fun i => hj _ _ _ (C.incident i))

theorem cyclic_map_iff (L : List ActiveEdge) (f : ActiveEdge → ActiveEdge)
    (hf : ∀ e, (f e).u = e.u ∧ (f e).v = e.v) : ListCyclic (L.map f) ↔ ListCyclic L := by
  constructor
  · rintro ⟨C⟩
    refine ⟨cycleTransfer (by simp) ?_ C⟩
    intro i a b h
    simp only [List.get_eq_getElem, List.getElem_map, ActiveEdge.Joins, hf] at h ⊢
    simpa using h
  · rintro ⟨C⟩
    refine ⟨cycleTransfer (by simp) ?_ C⟩
    intro i a b h
    simp only [List.get_eq_getElem, List.getElem_map, ActiveEdge.Joins, hf] at h ⊢
    simpa using h

theorem cyclic_cycleEdges {L : List ActiveEdge} (C : ListCycle L) : ListCyclic (cycleEdges C) := by
  have hlen : (cycleEdges C).length = C.length := by simp [cycleEdges]
  refine ⟨ListCycle.mk C.length C.positive C.vertex (fun i => Fin.cast hlen.symm i)
    C.vertices_distinct (fun a b hab => by simpa [Fin.ext_iff] using hab) ?_⟩
  intro i
  have h := C.incident i
  have e : (cycleEdges C).get (Fin.cast hlen.symm i) = L.get (C.edge i) := by
    simp [cycleEdges]; rfl
  rw [e]; exact h

theorem ofFn_get_subperm (L : List ActiveEdge) {k : ℕ} (σ : Fin k → Fin L.length)
    (hσ : Function.Injective σ) : (List.ofFn (fun i => L.get (σ i))).Subperm L := by
  have h1 : List.ofFn (fun i => L.get (σ i)) = (List.ofFn σ).map L.get := by
    rw [List.map_ofFn]; rfl
  have h2 : (List.ofFn σ).Subperm (List.finRange L.length) :=
    (List.nodup_ofFn.mpr hσ).subperm (fun x _ => List.mem_finRange x)
  rw [h1]
  obtain ⟨l, hp, hs⟩ := h2
  refine ⟨l.map L.get, hp.map _, ?_⟩
  have := hs.map L.get
  rwa [List.map_get_finRange] at this

theorem listWeight_append (L₁ L₂ : List ActiveEdge) :
    listWeight (L₁ ++ L₂) = listWeight L₁ + listWeight L₂ := by
  simp [listWeight]

theorem listWeight_subperm_le {L₁ L₂ : List ActiveEdge} (h : L₁.Subperm L₂)
    (hnn : ∀ e ∈ L₂, 0 ≤ e.weight) : listWeight L₁ ≤ listWeight L₂ := by
  obtain ⟨l, hp, hs⟩ := h
  unfold listWeight
  rw [← (hp.map ActiveEdge.weight).sum_eq]
  apply (hs.map ActiveEdge.weight).sum_le_sum
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  exact hnn e he

theorem ereal_eq_of_real_le_iff {a b : EReal} (h : ∀ t : ℝ, (t : EReal) ≤ a ↔ (t : EReal) ≤ b) :
    a = b := by
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact absurd ((h t).mp hta.le) (not_le.mpr hbt)
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    exact absurd ((h t).mpr hta.le) (not_le.mpr hbt)

theorem mem_listVertices {L : List ActiveEdge} {x : ℕ} :
    x ∈ listVertices L ↔ ∃ e ∈ L, e.u = x ∨ e.v = x := by
  simp only [listVertices, List.mem_toFinset, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

theorem not_cyclic_nil : ¬ ListCyclic [] := by
  rintro ⟨C⟩
  exact (C.edge ⟨0, C.positive⟩).elim0

noncomputable section
variable (G : WeightedGraph)

def L0 : List ActiveEdge := (List.finRange G.q).map (rec G (fun _ => 0))
def zsOf : List ActiveEdge := (L0 G).filter (fun e => decide (e.weight = 0))
def psOf : List ActiveEdge := (L0 G).filter (fun e => !decide (e.weight = 0))
noncomputable def anZ : Analysis := (runCharged (analyze (zsOf G))).1
def esOf : List ActiveEdge := (psOf G).map (relabel (representative (anZ G).mark))
def sampleRec (X : Fin G.q → ℝ) (e : ActiveEdge) : ActiveEdge :=
  { e with label := readTape G X e.original }

end

theorem runs_contractEdges (m : ℕ → ℕ) (l : List ActiveEdge) :
    Runs (contractEdges m l) (l.map (relabel (representative m))) (2 * l.length + 1) := by
  have := runs_cMap (f := fun e => (do
      tick
      return (⟨e.original, representative m e.u, representative m e.v,
        e.weight, e.label⟩ : ActiveEdge) : Charged ActiveEdge))
    (g := relabel (representative m)) (k := 1)
    (fun x => runs_bind' runs_tick (runs_pure _) rfl) l
  unfold contractEdges
  convert this using 2

theorem runs_sampleEdges (G : WeightedGraph) (es : List ActiveEdge) (X : Fin G.q → ℝ) :
    Runs (sampleEdges G es X) (es.map (sampleRec G X)) (2 * es.length + 1) := by
  have := runs_cMap (f := fun e => (do
      tick
      return (⟨e.original, e.u, e.v, e.weight, readTape G X e.original⟩ : ActiveEdge) :
        Charged ActiveEdge))
    (g := sampleRec G X) (k := 1)
    (fun x => runs_bind' runs_tick (runs_pure _) rfl) es
  unfold sampleEdges
  convert this using 2

theorem L0_length (G : WeightedGraph) : (L0 G).length = G.q := by simp [L0]

theorem mem_L0 {G : WeightedGraph} {e : ActiveEdge} : e ∈ L0 G ↔ ∃ i, rec G (fun _ => 0) i = e := by
  simp [L0]

theorem zsOf_eq (G : WeightedGraph) : zsOf G =
    ((List.finRange G.q).filter (fun e => decide (G.weight e = 0))).map (rec G (fun _ => 0)) := by
  simp only [zsOf, L0, List.filter_map]; rfl

theorem psOf_eq (G : WeightedGraph) : psOf G =
    ((List.finRange G.q).filter (fun e => !decide (G.weight e = 0))).map (rec G (fun _ => 0)) := by
  simp only [psOf, L0, List.filter_map]; rfl

theorem L0_cyclic_iff (G : WeightedGraph) : ListCyclic (L0 G) ↔ Nonempty (Cycle G) := by
  have := (edgeList_bridge G).1 (fun _ => 0) (fun _ => true)
  rw [List.filter_true] at this
  refine this.trans ?_
  simp

theorem zs_cyclic_iff (G : WeightedGraph) :
    ListCyclic (zsOf G) ↔ ∃ C : Cycle G, ∀ i, G.weight (C.edge i) = 0 := by
  have := (edgeList_bridge G).1 (fun _ => 0) (fun e => decide (G.weight e = 0))
  rw [zsOf_eq]
  refine this.trans ?_
  simp

theorem sample_rec (G : WeightedGraph) (X : Fin G.q → ℝ) (Y : Fin G.q → ℝ) (i : Fin G.q) :
    sampleRec G X (rec G Y i) = rec G X i := by
  simp [sampleRec, rec, readTape]

theorem perm_cyclic {L M : List ActiveEdge} (h : L.Perm M) (hL : ListCyclic L) : ListCyclic M := by
  obtain ⟨C⟩ := hL
  obtain ⟨C', -⟩ := (listGraph_api).2.2.1 L M id (fun e => ⟨rfl, rfl⟩) (by simpa using h.subperm) C
  exact ⟨C'⟩

theorem subperm_cyclic {L M : List ActiveEdge} (h : L.Subperm M) (hL : ListCyclic L) :
    ListCyclic M := by
  obtain ⟨C⟩ := hL
  obtain ⟨C', -⟩ := (listGraph_api).2.2.1 L M id (fun e => ⟨rfl, rfl⟩) (by simpa using h) C
  exact ⟨C'⟩

theorem zeroExt_le_iff (G : WeightedGraph) (X : Fin G.q → ℝ) (t : ℝ) (e : Fin G.q) :
    (t : EReal) ≤ zeroExtendedLabels G X e ↔ (G.weight e = 0 ∨ t ≤ X e) := by
  unfold zeroExtendedLabels
  by_cases h : G.weight e = 0 <;> simp [h]

theorem threshold_eq (G : WeightedGraph) (hZ : ¬ ListCyclic (zsOf G))
    (hφ : ∀ x y, representative (anZ G).mark x = representative (anZ G).mark y ↔
      Relation.ReflTransGen (listAdj (zsOf G)) x y) (X : Fin G.q → ℝ) :
    listThreshold ((esOf G).map (sampleRec G X)) = criticalThreshold G (zeroExtendedLabels G X) := by
  apply ereal_eq_of_real_le_iff
  intro t
  set φ := representative (anZ G).mark with hφdef
  set idx := List.finRange G.q with hidx
  set qz : Fin G.q → Bool := fun e => decide (G.weight e = 0) with hqz
  set qt : Fin G.q → Bool := fun e => decide (t ≤ X e) with hqt
  set qB : Fin G.q → Bool := fun e => decide (G.weight e = 0) || decide (t ≤ X e) with hqB
  set P := (idx.filter (fun e => !qz e)).map (rec G X) with hP
  set Pt := ((idx.filter (fun e => !qz e)).filter qt).map (rec G X) with hPt
  have h1 : (esOf G).map (sampleRec G X) = P.map (relabel φ) := by
    rw [esOf, psOf_eq, hP, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Function.comp, relabel, sampleRec, rec, readTape, hφdef]
  have h2 : (P.map (relabel φ)).filter (fun e => decide (t ≤ e.label)) = Pt.map (relabel φ) := by
    rw [List.filter_map, hP, hPt, List.filter_map]
    rfl
  have h3 : ((zsOf G ++ Pt).map (sampleRec G X)).Perm ((idx.filter qB).map (rec G X)) := by
    have e0 : (zsOf G ++ Pt).map (sampleRec G X) =
        ((idx.filter qz) ++ ((idx.filter (fun e => !qz e)).filter qt)).map (rec G X) := by
      rw [zsOf_eq, hPt, List.map_append, List.map_append, List.map_map, List.map_map]
      congr 1
      · apply List.map_congr_left; intro i _; exact sample_rec G X _ i
      · apply List.map_congr_left; intro i _; exact sample_rec G X X i
    rw [e0]
    apply List.Perm.map
    have e1 : (idx.filter qB).filter qz = idx.filter qz := by
      rw [List.filter_filter]; apply List.filter_congr
      intro x _; by_cases h : G.weight x = 0 <;> simp [h, hqz, hqB]
    have e2 : (idx.filter qB).filter (fun e => !qz e) = (idx.filter (fun e => !qz e)).filter qt := by
      rw [List.filter_filter, List.filter_filter]; apply List.filter_congr
      intro x _; by_cases h : G.weight x = 0 <;> simp [h, hqz, hqB, hqt]
    rw [← e1, ← e2]
    exact List.filter_append_perm qz (idx.filter qB)
  rw [(listGraph_api).2.2.2.1, h1, h2, ← contract_cyclic_iff (zsOf G) Pt φ hZ hφ,
    ← cyclic_map_iff _ (sampleRec G X) (fun e => ⟨rfl, rfl⟩),
    (edgeList_bridge G).2.1]
  constructor
  · intro h
    have := perm_cyclic h3 h
    obtain ⟨C, hC⟩ := ((edgeList_bridge G).1 X qB).mp this
    refine ⟨C, fun i => (zeroExt_le_iff G X t _).mpr ?_⟩
    have := hC i
    simpa [hqB] using this
  · rintro ⟨C, hC⟩
    have h4 : ListCyclic ((idx.filter qB).map (rec G X)) := by
      refine ((edgeList_bridge G).1 X qB).mpr ⟨C, fun i => ?_⟩
      have := (zeroExt_le_iff G X t _).mp (hC i)
      simpa [hqB] using this
    exact perm_cyclic h3.symm h4

theorem L0_weight_nonneg {G : WeightedGraph} (hW : VehicleRoutingSurvey.Routing.Nonnegative G) :
    ∀ e ∈ L0 G, 0 ≤ e.weight := by
  intro e he
  obtain ⟨i, rfl⟩ := mem_L0.mp he
  exact hW i

theorem zs_ps_perm (G : WeightedGraph) : (zsOf G ++ psOf G).Perm (L0 G) :=
  List.filter_append_perm _ _

theorem girth_le_es_cycle (G : WeightedGraph) (hW : VehicleRoutingSurvey.Routing.Nonnegative G)
    (hZ : ¬ ListCyclic (zsOf G))
    (hφ : ∀ x y, representative (anZ G).mark x = representative (anZ G).mark y ↔
      Relation.ReflTransGen (listAdj (zsOf G)) x y) (C : ListCycle (esOf G)) :
    girth G ≤ ENNReal.ofReal (listWeight (cycleEdges C)) := by
  set φ := representative (anZ G).mark with hφdef
  set ps := psOf G
  have hlen : (esOf G).length = ps.length := by simp [esOf, ps]
  set P' := List.ofFn (fun i : Fin C.length => ps.get (Fin.cast hlen (C.edge i))) with hP'
  have hmap : P'.map (relabel φ) = cycleEdges C := by
    rw [hP', List.map_ofFn, cycleEdges]
    congr 1; funext i
    simp [esOf, ps, φ]
    rfl
  have hsub : P'.Subperm ps :=
    ofFn_get_subperm ps (fun i => Fin.cast hlen (C.edge i))
      (fun a b h => C.edges_distinct (by simpa [Fin.ext_iff] using h))
  have hcyc : ListCyclic (zsOf G ++ P') := by
    rw [contract_cyclic_iff (zsOf G) P' φ hZ hφ, hmap]
    exact cyclic_cycleEdges C
  obtain ⟨D⟩ := hcyc
  have hsub2 : (zsOf G ++ P').Subperm (L0 G) := by
    obtain ⟨l, hp, hs⟩ := hsub
    refine (List.Subperm.trans ⟨zsOf G ++ l, hp.append_left _, hs.append_left _⟩
      (zs_ps_perm G).subperm)
  obtain ⟨D', hD'⟩ := (listGraph_api).2.2.1 (zsOf G ++ P') (L0 G) id (fun e => ⟨rfl, rfl⟩)
    (by simpa using hsub2) D
  obtain ⟨CG, hCG⟩ := cycle_of_listCycle G (fun _ => 0) D'
  have hnn : ∀ e ∈ zsOf G ++ P', 0 ≤ e.weight := fun e he =>
    L0_weight_nonneg hW e (hsub2.subset he)
  have hw1 : listWeight (cycleEdges D) ≤ listWeight (zsOf G ++ P') :=
    listWeight_subperm_le ((listGraph_api).2.1 _ D) hnn
  have hzs0 : listWeight (zsOf G) = 0 := by
    unfold listWeight
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := (List.mem_filter.mp he).2
    simpa using this
  have hw2 : listWeight P' = listWeight (cycleEdges C) := by
    rw [← hmap]; simp [listWeight, relabel, Function.comp_def]
  rw [listWeight_append, hzs0, zero_add, hw2] at hw1
  have hCGw : cycleWeight CG = listWeight (cycleEdges D) := by
    have : listWeight (cycleEdges D') = listWeight (cycleEdges D) := by rw [hD', List.map_id]
    exact hCG.trans this
  calc girth G ≤ ENNReal.ofReal (cycleWeight CG) := iInf_le _ CG
    _ ≤ ENNReal.ofReal (listWeight (cycleEdges C)) :=
      ENNReal.ofReal_le_ofReal (hCGw ▸ hw1)

theorem analyze_runs (L : List ActiveEdge) :
    Runs (analyze L) (runCharged (analyze L)).1 (runCharged (analyze L)).2 := by
  obtain ⟨C, -, h⟩ := analyze_spec
  exact (h L).1

theorem prepare_runs_zero (G : WeightedGraph) (hq : G.q = 0) : Runs (prepare G) .forest (1 + 0) := by
  unfold prepare
  refine runs_bind runs_tick ?_
  rw [if_pos hq]
  exact runs_pure _

theorem prepare_runs_forest (G : WeightedGraph) (hq : G.q ≠ 0)
    (h1 : (runCharged (analyze (L0 G))).1.cyclic = false) :
    Runs (prepare G) .forest
      (1 + ((2 * G.q + 1) + ((runCharged (analyze (L0 G))).2 + 0))) := by
  unfold prepare
  refine runs_bind runs_tick ?_
  rw [if_neg hq]
  refine runs_bind (runs_loadEdges G) ?_
  refine runs_bind (analyze_runs _) ?_
  rw [if_pos (by simp; exact h1)]
  exact runs_pure _

theorem prepare_runs_zc (G : WeightedGraph) (hq : G.q ≠ 0)
    (h1 : (runCharged (analyze (L0 G))).1.cyclic = true)
    (h2 : (anZ G).cyclic = true) :
    Runs (prepare G) .zeroCycle
      (1 + ((2 * G.q + 1) + ((runCharged (analyze (L0 G))).2 + (((L0 G).length + 1) +
        ((runCharged (analyze (zsOf G))).2 + 0))))) := by
  unfold prepare
  refine runs_bind runs_tick ?_
  rw [if_neg hq]
  refine runs_bind (runs_loadEdges G) ?_
  refine runs_bind (analyze_runs _) ?_
  rw [if_neg (by simp; exact h1)]
  refine runs_bind (runs_splitZero _) ?_
  dsimp only
  refine runs_bind (analyze_runs _) ?_
  rw [if_pos (by simpa [anZ, zsOf, L0] using h2)]
  exact runs_pure _

theorem prepare_runs_pos (G : WeightedGraph) (hq : G.q ≠ 0)
    (h1 : (runCharged (analyze (L0 G))).1.cyclic = true)
    (h2 : (anZ G).cyclic = false) :
    Runs (prepare G) (.positive (runCharged (analyze (esOf G))).1.vertices (esOf G))
      (1 + ((2 * G.q + 1) + ((runCharged (analyze (L0 G))).2 + (((L0 G).length + 1) +
        ((runCharged (analyze (zsOf G))).2 + ((2 * (psOf G).length + 1) +
          ((runCharged (analyze (esOf G))).2 + 0))))))) := by
  unfold prepare
  refine runs_bind runs_tick ?_
  rw [if_neg hq]
  refine runs_bind (runs_loadEdges G) ?_
  refine runs_bind (analyze_runs _) ?_
  rw [if_neg (by simp; exact h1)]
  refine runs_bind (runs_splitZero _) ?_
  dsimp only
  refine runs_bind (analyze_runs _) ?_
  rw [if_neg (by simpa [anZ, zsOf, L0] using h2)]
  refine runs_bind (runs_contractEdges _ _) ?_
  refine runs_bind (analyze_runs _) ?_
  exact runs_pure _

theorem L0_endpoints {G : WeightedGraph} {e : ActiveEdge} (he : e ∈ L0 G) :
    e.u < G.n ∧ e.v < G.n := by
  obtain ⟨i, rfl⟩ := mem_L0.mp he
  exact ⟨(G.tail i).isLt, (G.head i).isLt⟩

theorem zsOf_sub (G : WeightedGraph) : (zsOf G).Sublist (L0 G) := List.filter_sublist
theorem psOf_sub (G : WeightedGraph) : (psOf G).Sublist (L0 G) := List.filter_sublist

theorem es_cyclic (G : WeightedGraph) (h0 : ListCyclic (L0 G)) (hZ : ¬ ListCyclic (zsOf G))
    (hφ : ∀ x y, representative (anZ G).mark x = representative (anZ G).mark y ↔
      Relation.ReflTransGen (listAdj (zsOf G)) x y) : ListCyclic (esOf G) := by
  rw [esOf, ← contract_cyclic_iff (zsOf G) (psOf G) _ hZ hφ]
  exact perm_cyclic (zs_ps_perm G).symm h0

theorem es_vertices_lt (G : WeightedGraph)
    (hmark : ∀ x, (anZ G).mark x ≠ 0 ↔ x ∈ listVertices (zsOf G))
    (hrepV : ∀ x ∈ listVertices (zsOf G), representative (anZ G).mark x ∈ listVertices (zsOf G)) :
    ∀ x ∈ listVertices (esOf G), x < G.n := by
  have hzsV : ∀ x ∈ listVertices (zsOf G), x < G.n := by
    intro x hx
    obtain ⟨e, he, h | h⟩ := mem_listVertices.mp hx
    · rw [← h]; exact (L0_endpoints ((zsOf_sub G).subset he)).1
    · rw [← h]; exact (L0_endpoints ((zsOf_sub G).subset he)).2
  have key : ∀ y, y < G.n → representative (anZ G).mark y < G.n := by
    intro y hy
    by_cases hyz : y ∈ listVertices (zsOf G)
    · exact hzsV _ (hrepV y hyz)
    · have h0 : (anZ G).mark y = 0 := by
        by_contra h; exact hyz ((hmark y).mp h)
      simp [representative, h0, hy]
  intro x hx
  obtain ⟨e, he, h⟩ := mem_listVertices.mp hx
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hb := L0_endpoints ((psOf_sub G).subset he')
  rcases h with h | h
  · rw [← h]; exact key _ hb.1
  · rw [← h]; exact key _ hb.2

end GirthFiltering.RandomFiltering.PrepAux

open GirthFiltering.RandomFiltering GirthFiltering.RandomFiltering.PrepAux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : WeightedGraph), Admissible G →
      CostAdditive (prepare G) ∧
      ((runCharged (prepare G)).1 = .forest ↔ girth G = ⊤) ∧
      ((runCharged (prepare G)).1 = .zeroCycle ↔ girth G = 0) ∧
      ((runCharged (prepare G)).2 : ℝ) ≤ C * (G.q + 1 : ℕ) ∧
      (∀ (nv : ℕ) (es : List ActiveEdge),
        (runCharged (prepare G)).1 = .positive nv es →
        0 < nv ∧ es ≠ [] ∧ nv ≤ G.n ∧ es.length ≤ G.q ∧
        (∀ e ∈ es, 0 < e.weight) ∧
        nv = (listVertices es).card ∧
        (es.map ActiveEdge.original).Nodup ∧
        (∀ e ∈ es, ∃ h : e.original < G.q, e.weight = G.weight ⟨e.original, h⟩) ∧
        (∀ C : ListCycle es, girth G ≤ ENNReal.ofReal (listWeight (cycleEdges C))) ∧
        (∀ X : Fin G.q → ℝ,
          listThreshold (es.map (fun e => { e with label := readTape G X e.original })) =
            criticalThreshold G (zeroExtendedLabels G X)) ∧
        (∀ X : Fin G.q → ℝ,
          CostAdditive (do findThreshold (← sampleEdges G es X)) ∧
          (runCharged (do findThreshold (← sampleEdges G es X))).1 =
            criticalThreshold G (zeroExtendedLabels G X) ∧
          ((runCharged (do findThreshold (← sampleEdges G es X))).2 : ℝ) ≤
            C * (G.q + 1 : ℕ))) := by
  obtain ⟨Ca, hCa, hA⟩ := analyze_spec
  obtain ⟨Cf, hCf, hF⟩ := findThreshold_spec
  refine ⟨10 + 3 * Ca + Cf, by positivity, fun G hG => ?_⟩
  have hW := hG.2.1
  have hcA : ∀ L : List ActiveEdge, ((runCharged (analyze L)).2 : ℝ) ≤ Ca * ((L.length : ℝ) + 1) := by
    intro L; have := (hA L).2.1; push_cast at this; exact this
  have hqR : (0 : ℝ) ≤ G.q := Nat.cast_nonneg _
  by_cases hq : G.q = 0
  · have hr := prepare_runs_zero G hq
    have hnil : IsEmpty (Cycle G) := ⟨fun C => by
      have := (C.edge ⟨0, C.positive⟩).isLt; omega⟩
    have htop : girth G = ⊤ := (girth_eq_top_iff G).mpr hnil
    rw [hr.run]
    refine ⟨hr.ca, by simp [htop], ?_, ?_, ?_⟩
    · simp [htop]
    · push_cast; nlinarith
    · intro nv es h; simp at h
  have hcyc0 : (runCharged (analyze (L0 G))).1.cyclic = true ↔ Nonempty (Cycle G) :=
    ((hA (L0 G)).2.2.1).trans (L0_cyclic_iff G)
  have hlenL0 : ((L0 G).length : ℝ) = G.q := by rw [L0_length]
  have hzsl : ((zsOf G).length : ℝ) ≤ G.q := by
    rw [← hlenL0]; exact_mod_cast (zsOf_sub G).length_le
  have hpsl : ((psOf G).length : ℝ) ≤ G.q := by
    rw [← hlenL0]; exact_mod_cast (psOf_sub G).length_le
  have hesl : (esOf G).length = (psOf G).length := by simp [esOf]
  cases h1 : (runCharged (analyze (L0 G))).1.cyclic
  · -- forest
    have hr := prepare_runs_forest G hq h1
    have hnil : IsEmpty (Cycle G) := by
      rw [← not_nonempty_iff, ← hcyc0, h1]; simp
    have htop : girth G = ⊤ := (girth_eq_top_iff G).mpr hnil
    rw [hr.run]
    refine ⟨hr.ca, by simp [htop], ?_, ?_, ?_⟩
    · simp [htop]
    · have := hcA (L0 G)
      rw [hlenL0] at this
      push_cast; nlinarith
    · intro nv es h; simp at h
  have hne : Nonempty (Cycle G) := hcyc0.mp h1
  have hntop : girth G ≠ ⊤ := by
    rw [Ne, girth_eq_top_iff, not_isEmpty_iff]; exact hne
  have hzcyc : (anZ G).cyclic = true ↔ ∃ C : Cycle G, ∀ i, G.weight (C.edge i) = 0 :=
    ((hA (zsOf G)).2.2.1).trans (zs_cyclic_iff G)
  cases h2 : (anZ G).cyclic
  case true =>
    have hr := prepare_runs_zc G hq h1 h2
    have hz : girth G = 0 := (girth_eq_zero_iff G hW).mpr (hzcyc.mp h2)
    rw [hr.run]
    refine ⟨hr.ca, by simp [hntop], by simp [hz], ?_, ?_⟩
    · have := hcA (L0 G)
      have h' := hcA (zsOf G)
      rw [hlenL0] at this
      push_cast; rw [hlenL0]; nlinarith
    · intro nv es h; simp at h
  case false =>
    have hr := prepare_runs_pos G hq h1 h2
    have hnz : girth G ≠ 0 := by
      rw [Ne, girth_eq_zero_iff G hW, ← hzcyc, h2]; simp
    have hZ : ¬ ListCyclic (zsOf G) := by
      rw [← (hA (zsOf G)).2.2.1]; exact fun h => by simp [anZ] at h2; rw [h2] at h; simp at h
    have hφ := (hA (zsOf G)).2.2.2.2.2.1
    have hmark := (hA (zsOf G)).2.2.2.2.1
    have hrepV := (hA (zsOf G)).2.2.2.2.2.2.1
    have h0 : ListCyclic (L0 G) := ((hA (L0 G)).2.2.1).mp h1
    rw [hr.run]
    refine ⟨hr.ca, by simp [hntop], by simp [hnz], ?_, ?_⟩
    · have c1 := hcA (L0 G)
      have c2 := hcA (zsOf G)
      have c3 := hcA (esOf G)
      rw [hlenL0] at c1
      rw [hesl] at c3
      push_cast; rw [hlenL0]
      nlinarith
    · intro nv es hpe
      simp only [Prepared.positive.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      have hesc := es_cyclic G h0 hZ hφ
      have hesne : esOf G ≠ [] := by
        intro h; rw [h] at hesc; exact not_cyclic_nil hesc
      have hverts := (hA (esOf G)).2.2.2.1
      refine ⟨?_, hesne, ?_, ?_, ?_, hverts, ?_, ?_, girth_le_es_cycle G hW hZ hφ,
        threshold_eq G hZ hφ, ?_⟩
      · rw [hverts]
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hesne
        exact Finset.card_pos.mpr ⟨e.u, mem_listVertices.mpr ⟨e, he, Or.inl rfl⟩⟩
      · rw [hverts]
        calc (listVertices (esOf G)).card ≤ (Finset.range G.n).card :=
              Finset.card_le_card (fun x hx => Finset.mem_range.mpr
                (es_vertices_lt G hmark hrepV x hx))
          _ = G.n := Finset.card_range _
      · rw [hesl]; exact_mod_cast (by exact_mod_cast hpsl : ((psOf G).length : ℝ) ≤ G.q)
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have hm := List.mem_filter.mp he'
        obtain ⟨i, rfl⟩ := mem_L0.mp hm.1
        have hw0 : G.weight i ≠ 0 := by
          have := hm.2; simp [rec] at this; exact of_decide_eq_false this
        exact lt_of_le_of_ne (hW i) (Ne.symm hw0)
      · have e1 : (esOf G).map ActiveEdge.original = (psOf G).map ActiveEdge.original := by
          simp [esOf, relabel, Function.comp_def]
        rw [e1]
        have e2 : (L0 G).map ActiveEdge.original = (List.finRange G.q).map Fin.val := by
          simp [L0, rec, Function.comp_def]
        have hnd : ((L0 G).map ActiveEdge.original).Nodup := by
          rw [e2]; exact (List.nodup_finRange _).map Fin.val_injective
        exact ((psOf_sub G).map _).nodup hnd
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        obtain ⟨i, rfl⟩ := mem_L0.mp (List.mem_filter.mp he').1
        exact ⟨i.isLt, rfl⟩
      · intro X
        set S := (esOf G).map (sampleRec G X) with hS
        have hrF : Runs (findThreshold S) (runCharged (findThreshold S)).1
            (runCharged (findThreshold S)).2 := (hF S).1
        have hk := runs_bind (runs_sampleEdges G (esOf G) X) hrF
        have hSl : S.length = (esOf G).length := by simp [hS]
        refine ⟨hk.ca, ?_, ?_⟩
        · rw [hk.run]; dsimp only
          rw [(hF S).2.1]; exact threshold_eq G hZ hφ X
        · rw [hk.run]; dsimp only
          have cf := (hF S).2.2
          rw [hSl, hesl] at cf
          push_cast at cf ⊢
          rw [hesl]
          nlinarith
