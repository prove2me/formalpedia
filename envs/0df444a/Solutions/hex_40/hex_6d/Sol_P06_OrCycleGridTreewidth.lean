-- Prove2me | solution 1 for P06_OrCycleGridTreewidth
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T07:04:50.902637+00:00
-- url     : https://prove2.me/submissions/e3c1ea44-8cd9-49fc-920a-887b3d06fd49

import Definitions.hex_2c.hex_f2.Def_P06_OrCycleGridEncoding


/-! A reusable cross bramble from disjoint row and column bands. No Helly or
other treewidth theorem is assumed here. -/

namespace P06GridBramble
open SimpleGraph

variable {V : Type} [DecidableEq V] {n : ℕ}

def Within (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, ∀ x ∈ p.support, x ∈ S

structure CrossBands (G : SimpleGraph V) (n : ℕ) where
  row : Fin n → Finset V
  col : Fin n → Finset V
  row_disjoint : ∀ i j, i ≠ j → Disjoint (row i) (row j)
  col_disjoint : ∀ i j, i ≠ j → Disjoint (col i) (col j)
  row_connected : ∀ i a b, a ∈ row i → b ∈ row i → Within G (row i) a b
  col_connected : ∀ i a b, a ∈ col i → b ∈ col i → Within G (col i) a b
  cross : ∀ i j, ∃ x, x ∈ row i ∧ x ∈ col j

def crossSet {G : SimpleGraph V} (C : CrossBands G n) (ij : Fin n × Fin n) : Finset V :=
  C.row ij.1 ∪ C.col ij.2

theorem cross_nonempty {G : SimpleGraph V} (C : CrossBands G n) (ij : Fin n × Fin n) :
    (crossSet C ij).Nonempty := by
  obtain ⟨x, hx, _⟩ := C.cross ij.1 ij.2
  exact ⟨x, Finset.mem_union_left _ hx⟩

theorem crosses_intersect {G : SimpleGraph V} (C : CrossBands G n)
    (a b : Fin n × Fin n) :
    ∃ x, x ∈ crossSet C a ∧ x ∈ crossSet C b := by
  obtain ⟨x, hr, hc⟩ := C.cross a.1 b.2
  exact ⟨x, Finset.mem_union_left _ hr, Finset.mem_union_right _ hc⟩

theorem cross_connected {G : SimpleGraph V} (C : CrossBands G n)
    (ij : Fin n × Fin n) (a b : V) (ha : a ∈ crossSet C ij)
    (hb : b ∈ crossSet C ij) : Within G (crossSet C ij) a b := by
  obtain ⟨x, hxrow, hxcol⟩ := C.cross ij.1 ij.2
  have to_cross (v : V) (hv : v ∈ crossSet C ij) : Within G (crossSet C ij) v x := by
    rcases Finset.mem_union.mp hv with hr | hc
    · obtain ⟨p, hp⟩ := C.row_connected ij.1 v x hr hxrow
      exact ⟨p, fun u hu => Finset.mem_union_left _ (hp u hu)⟩
    · obtain ⟨p, hp⟩ := C.col_connected ij.2 v x hc hxcol
      exact ⟨p, fun u hu => Finset.mem_union_right _ (hp u hu)⟩
  obtain ⟨p, hp⟩ := to_cross a ha
  obtain ⟨q, hq⟩ := to_cross b hb
  refine ⟨p.append q.reverse, ?_⟩
  intro u hu
  rw [Walk.support_append, Walk.support_reverse] at hu
  rcases List.mem_append.mp hu with hp' | hq'
  · exact hp u hp'
  · exact hq u (List.mem_reverse.mp (List.mem_of_mem_tail hq'))

private theorem all_bands_hit_card (W : Finset V) (band : Fin n → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (band i) (band j))
    (hhit : ∀ i, ∃ x, x ∈ W ∧ x ∈ band i) : n ≤ W.card := by
  classical
  choose f hfW hfBand using hhit
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have hdis := hd i j hij
    exact (Finset.disjoint_left.mp hdis) (hfBand i) (h ▸ hfBand j)
  have hsub : Finset.univ.image f ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hfW i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  simpa using hcard

/-- Any transversal of all crosses has at least n vertices. -/
theorem transversal_card {G : SimpleGraph V} (C : CrossBands G n) (W : Finset V)
    (hhit : ∀ ij, ∃ x, x ∈ W ∧ x ∈ crossSet C ij) : n ≤ W.card := by
  by_contra hsmall
  have hr : ¬ ∀ i, ∃ x, x ∈ W ∧ x ∈ C.row i := by
    intro h
    exact hsmall (all_bands_hit_card W C.row C.row_disjoint h)
  have hc : ¬ ∀ j, ∃ x, x ∈ W ∧ x ∈ C.col j := by
    intro h
    exact hsmall (all_bands_hit_card W C.col C.col_disjoint h)
  push Not at hr hc
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hc
  obtain ⟨x, hxW, hx⟩ := hhit (i,j)
  rcases Finset.mem_union.mp hx with hxR | hxC
  · exact hi x hxW hxR
  · exact hj x hxW hxC

end P06GridBramble

namespace P06OrTseitinGraph

open SimpleGraph

variable {T I : Type*} {G : SimpleGraph T}

/-- The first entry into a connected set from `x` lies on every walk from
`x` to that set. Only the initial path, not the ambient tree, must be finite. -/
theorem tree_first_entry (hG : G.IsTree) (P : T → Prop) (hne : ∃ y, P y)
    (hc : ∀ a b, P a → P b → ∃ p : G.Walk a b, ∀ t ∈ p.support, P t) (x : T) :
    ∃ y, P y ∧ ∀ z, P z → ∀ r : G.Walk x z, y ∈ r.support := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path x a
  let s := p.support.toFinset.filter P
  have hhit : {t ∈ s | t ∈ p.support}.Nonempty := by
    exact ⟨a, by simp [s, p.end_mem_support, ha]⟩
  obtain ⟨y, hys, hy, hfirst⟩ := p.exists_mem_support_forall_mem_support_imp_eq s hhit
  have hpy := (Finset.mem_filter.mp hys).2
  refine ⟨y, hpy, ?_⟩
  intro z hz r
  obtain ⟨q, hq⟩ := hc y z hpy hz
  let u := p.takeUntil y hy
  let v : G.Walk y z := q.toPath.val
  have hv : v.IsPath := q.toPath.property
  have htail := hv.support_nodup
  rw [← v.cons_tail_support, List.nodup_cons] at htail
  have huv : (u.append v).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨(hp.takeUntil hy).support_nodup, htail.2, ?_⟩
    intro t ht ht'
    have htq := q.support_toPath_subset_support (List.mem_of_mem_tail ht')
    have hts : t ∈ s := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (p.support_takeUntil_subset_support hy ht), hq t htq⟩
    exact htail.1 (hfirst t hts ht ▸ ht')
  have heq : u.append v = r.toPath.val :=
    (hG.existsUnique_path x z).unique huv r.toPath.property
  apply r.support_toPath_subset_support
  rw [← heq]
  exact Walk.support_subset_support_append_left _ _ u.end_mem_support

/-- Finite Helly for connected vertex predicates in a tree. At each insertion
move the common vertex to the first entry into the new set. For an empty
family use the nonemptiness supplied by tree connectedness. -/
theorem tree_helly [Finite I] (hG : G.IsTree) (P : I → T → Prop)
    (hne : ∀ i, ∃ t, P i t)
    (hc : ∀ i a b, P i a → P i b → ∃ p : G.Walk a b, ∀ t ∈ p.support, P i t)
    (hp : ∀ i j, i ≠ j → ∃ t, P i t ∧ P j t) :
    ∃ t, ∀ i, P i t := by
  classical
  let := Fintype.ofFinite I
  have meet (s : Finset I) : ∃ t, ∀ i ∈ s, P i t := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x⟩ := hG.connected.nonempty
      exact ⟨x, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, hentry⟩ := tree_first_entry hG (P i) (hne i) (hc i) x
      refine ⟨y, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hy
      obtain ⟨z, hzi, hzj⟩ := hp i j (fun h => hi (h.symm ▸ hj))
      obtain ⟨r, hr⟩ := hc j x z (hx j hj) hzj
      exact hr y (hentry z hzi r)
  simpa using meet Finset.univ


end P06OrTseitinGraph

namespace P06GridBramble
open SimpleGraph

variable {V W : Type} [DecidableEq W] {n : ℕ}
  {G : SimpleGraph V} {H : SimpleGraph W}
  (vertex : V → W) (edge : Sym2 V → W)

/-- Subdivide only edges internal to the band. Enumerating pairs from the
band itself avoids any finiteness requirement on the ambient graphs. -/
noncomputable def subdivisionBand (G : SimpleGraph V) (S : Finset V) : Finset W := by
  classical
  exact S.image vertex ∪ ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).image
    (fun p => edge s(p.1, p.2))

theorem mem_subdivisionBand {S : Finset V} {x : W} :
    x ∈ subdivisionBand vertex edge G S ↔
      (∃ u ∈ S, vertex u = x) ∨ (∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ edge s(u, v) = x) := by
  classical
  unfold subdivisionBand
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨u, v⟩, h, he⟩
    obtain ⟨hp, huv⟩ := Finset.mem_filter.mp h
    exact ⟨u, (Finset.mem_product.mp hp).1, v, (Finset.mem_product.mp hp).2, huv, he⟩
  · rintro ⟨u, hu, v, hv, huv, he⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hu hv, huv⟩, he⟩

private theorem vertex_mem_band {S : Finset V} {u : V} (hu : u ∈ S) :
    vertex u ∈ subdivisionBand vertex edge G S :=
  (mem_subdivisionBand vertex edge).mpr (.inl ⟨u, hu, rfl⟩)

theorem subdivisionBand_disjoint (hv : Function.Injective vertex) (he : Function.Injective edge)
    (hsep : ∀ v e, vertex v ≠ edge e) {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (subdivisionBand vertex edge G S) (subdivisionBand vertex edge G T) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [mem_subdivisionBand] at hx hy
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, _, _, rfl⟩ <;>
    rcases hy with ⟨a, ha, h⟩ | ⟨a, ha, b, hb, _, h⟩
  · exact Finset.disjoint_left.mp hd hu (hv h ▸ ha)
  · exact hsep _ _ h.symm
  · exact hsep _ _ h
  · rcases Sym2.eq_iff.mp (he h) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Finset.disjoint_left.mp hd hu ha
    · exact Finset.disjoint_left.mp hd hu hb

omit [DecidableEq W] in
private theorem join_within {S : Finset W} {x y z : W}
    (hxy : Within H S x y) (hyz : Within H S y z) : Within H S x z := by
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := hyz
  refine ⟨p.append q, ?_⟩
  intro t ht
  rw [Walk.support_append] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hp t ht
  · exact hq t (List.mem_of_mem_tail ht)

variable (hsub : ∀ u v, G.Adj u v → H.Adj (vertex u) (edge s(u, v)) ∧
  H.Adj (edge s(u, v)) (vertex v))

include hsub in
private theorem lift_within {S : Finset V} {u v : V} (h : Within G S u v) :
    Within H (subdivisionBand vertex edge G S) (vertex u) (vertex v) := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil =>
    exact ⟨.nil, by simpa using vertex_mem_band (G := G) vertex edge (hp _ (Walk.start_mem_support _))⟩
  | @cons a b c hab p ih =>
    have ha := hp a (by simp)
    have hp' : ∀ x ∈ p.support, x ∈ S := fun x hx => hp x (by simp [hx])
    have hb := hp' b p.start_mem_support
    have he : edge s(a, b) ∈ subdivisionBand vertex edge G S :=
      (mem_subdivisionBand vertex edge).mpr (.inr ⟨a, ha, b, hb, hab, rfl⟩)
    obtain ⟨q, hq⟩ := ih hp'
    obtain ⟨h₁, h₂⟩ := hsub a b hab
    refine ⟨.cons h₁ (.cons h₂ q), ?_⟩
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact vertex_mem_band vertex edge ha
    · exact he
    · exact hq x hx

include hsub in
theorem subdivisionBand_connected {S : Finset V}
    (hc : ∀ a b, a ∈ S → b ∈ S → Within G S a b) :
    ∀ x y, x ∈ subdivisionBand vertex edge G S → y ∈ subdivisionBand vertex edge G S →
      Within H (subdivisionBand vertex edge G S) x y := by
  have attach (x : W) (hx : x ∈ subdivisionBand vertex edge G S) :
      ∃ u ∈ S, Within H (subdivisionBand vertex edge G S) x (vertex u) := by
    rcases (mem_subdivisionBand vertex edge).mp hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, huv, rfl⟩
    · exact ⟨u, hu, .nil, by simpa using hx⟩
    · refine ⟨v, hv, .cons (hsub u v huv).2 .nil, ?_⟩
      simp [hx, vertex_mem_band (G := G) vertex edge hv]
  intro x y hx hy
  obtain ⟨u, hu, hxu⟩ := attach x hx
  obtain ⟨v, hv, p, hp⟩ := attach y hy
  refine join_within hxu (join_within (lift_within vertex edge hsub (hc u v hu hv)) ?_)
  exact ⟨p.reverse, fun t ht => hp t (by simpa using ht)⟩

/-- A subgraph realizing the one-subdivision of `G` carries the same number
of cross bands. Extra vertices and edges of `H` are immaterial. -/
noncomputable def CrossBands.subdivide (C : CrossBands G n)
    (hv : Function.Injective vertex) (he : Function.Injective edge)
    (hsep : ∀ v e, vertex v ≠ edge e)
    (hadj : ∀ u v, G.Adj u v → H.Adj (vertex u) (edge s(u, v)) ∧
      H.Adj (edge s(u, v)) (vertex v)) : CrossBands H n where
  row i := subdivisionBand vertex edge G (C.row i)
  col i := subdivisionBand vertex edge G (C.col i)
  row_disjoint i j hij := subdivisionBand_disjoint vertex edge hv he hsep (C.row_disjoint i j hij)
  col_disjoint i j hij := subdivisionBand_disjoint vertex edge hv he hsep (C.col_disjoint i j hij)
  row_connected i := subdivisionBand_connected vertex edge hadj (C.row_connected i)
  col_connected i := subdivisionBand_connected vertex edge hadj (C.col_connected i)
  cross i j := by
    obtain ⟨x, hr, hc⟩ := C.cross i j
    exact ⟨vertex x, vertex_mem_band vertex edge hr, vertex_mem_band vertex edge hc⟩

include hsub in
theorem subdivision_cross_bands (C : CrossBands G n)
    (hv : Function.Injective vertex) (he : Function.Injective edge)
    (hsep : ∀ v e, vertex v ≠ edge e) : Nonempty (CrossBands H n) :=
  ⟨C.subdivide vertex edge hv he hsep hsub⟩


end P06GridBramble
namespace P06OrTseitinGraph
/-- Gate-to-gate input reachability. -/
inductive GateReach {Lit Gate : Type*} (inputs : Gate → Finset (Input Lit Gate)) : Gate → Gate → Prop
  | refl (g) : GateReach inputs g g
  | step {g h k} : Sum.inr h ∈ inputs g → GateReach inputs h k →
      GateReach inputs g k

namespace GateReach

theorem trans {Lit Gate : Type*} {inputs : Gate → Finset (Input Lit Gate)} {a b c : Gate}
    (hab : GateReach inputs a b) (hbc : GateReach inputs b c) :
    GateReach inputs a c := by
  induction hab with
  | refl => exact hbc
  | @step a b d hab hbd ih => exact .step hab (ih hbc)

end GateReach

/-- Literal support of a gate, as the set of actual literals below it. -/
noncomputable def support {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (g : Gate) : Finset Lit := by
  classical
  exact Finset.univ.filter (Derives C.inputs g)

/-- The source formula clause is the OR represented at its root gate. -/
noncomputable def clauseSupport {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) : Finset Lit :=
  support C (C.root c)

/-- Every gate has nonempty support, derived from nonempty fan-in and acyclicity. -/
theorem support_nonempty {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (g : Gate) : (support C g).Nonempty := by
  classical
  suffices h : ∀ n, ∀ g, C.rank g = n → (support C g).Nonempty by
    exact h (C.rank g) g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro g hg
      obtain ⟨s, hs⟩ := C.input_nonempty g
      cases s with
      | inl l =>
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Derives.literal hs⟩⟩
      | inr h =>
          have hlt : C.rank h < n := by rw [← hg]; exact C.rank_decreases hs
          obtain ⟨l, hl⟩ := ih (C.rank h) hlt h rfl
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Derives.gate hs
            (Finset.mem_filter.mp hl).2⟩⟩

/-- A child gate's support is contained in its parent's support. -/
theorem support_mono_input {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g h : Gate}
    (hh : Sum.inr h ∈ C.inputs g) : support C h ⊆ support C g := by
  classical
  intro l hl
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact Derives.gate hh hl

/-- Supports decrease along every gate-input path. -/
theorem support_mono_reach {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g h : Gate}
    (hh : GateReach C.inputs g h) : support C h ⊆ support C g := by
  induction hh with
  | refl => exact fun _ hl => hl
  | @step g h k hgh hhk ih => exact ih.trans (support_mono_input C hgh)

/-- At a support-one gate, every actual input has the same base variable. A child
is support-one too because all gates in this acyclic OR DAG have nonempty support. -/
def SingletonFor {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (v : Var) (g : Gate) : Prop :=
  (support C g).card = 1 ∧ ∀ l ∈ support C g, C.varOf l = v

def MultiGate {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (g : Gate) : Prop := 2 ≤ (support C g).card

/-- A path restricted to gates whose supports have size at least two. -/
inductive MultiReach {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) : Gate → Gate → Prop
  | refl {g} : MultiGate C g → MultiReach C g g
  | step {g h k} : Sum.inr h ∈ C.inputs g → MultiGate C g →
      MultiReach C h k → MultiReach C g k

/-- If the end of a path has support at least two, so does every preceding gate. -/
theorem reach_to_multi {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g h : Gate}
    (p : GateReach C.inputs g h) (hh : MultiGate C h) : MultiReach C g h := by
  induction p with
  | refl => exact .refl hh
  | @step g h k hgh hhk ih =>
      have hsub := support_mono_reach C hhk
      have hhm : MultiGate C h := by
        unfold MultiGate at hh ⊢
        exact le_trans hh (Finset.card_le_card hsub)
      have hgsub := support_mono_input C hgh
      have hgm : MultiGate C g := by
        unfold MultiGate at hhm ⊢
        exact le_trans hhm (Finset.card_le_card hgsub)
      exact .step hgh hgm (ih hh)


/-- Candidate variable-side branch set: original x, all support-one output variables,
and their long and binary short definition-clause vertices. -/
def variableBranch {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (v : Var) : Set (Vertex Gate Lit Var Clause) :=
  {n | match n with
    | .original w => w = v
    | .output g => SingletonFor C v g
    | .long g => SingletonFor C v g
    | .short g s => SingletonFor C v g ∧ s ∈ C.inputs g
    | .terminal _ => False}

/-- Candidate clause-side branch set: terminal C_j and all reachable multi-support
outputs and their long and binary short definition-clause vertices. -/
def clauseBranch {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) : Set (Vertex Gate Lit Var Clause) :=
  {n | match n with
    | .terminal d => d = c
    | .output g => GateReach C.inputs (C.root c) g ∧ MultiGate C g
    | .long g => GateReach C.inputs (C.root c) g ∧ MultiGate C g
    | .short g s => GateReach C.inputs (C.root c) g ∧ MultiGate C g ∧ s ∈ C.inputs g
    | .original _ => False}

/-- Incidence paths in the Tseitin bipartite graph. -/
inductive Walk {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) : Vertex Gate Lit Var Clause →
      Vertex Gate Lit Var Clause → Prop
  | refl (n) : Walk C n n
  | step {a b c} : Adj C a b → Walk C b c → Walk C a c

/-- Concatenate incidence walks. -/
theorem Walk.trans {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {a b c : Vertex Gate Lit Var Clause}
    (hab : Walk C a b) (hbc : Walk C b c) : Walk C a c := by
  induction hab with
  | refl => exact hbc
  | step had htail ih => exact .step had (ih hbc)

/-- Walks confined to a given vertex set. -/
inductive WalkWithin {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (S : Set (Vertex Gate Lit Var Clause)) :
    Vertex Gate Lit Var Clause → Vertex Gate Lit Var Clause → Prop
  | refl {a} : a ∈ S → WalkWithin C S a a
  | step {a b c} : a ∈ S → Adj C a b → b ∈ S →
      WalkWithin C S b c → WalkWithin C S a c

theorem WalkWithin.trans {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {S : Set (Vertex Gate Lit Var Clause)}
    {a b c : Vertex Gate Lit Var Clause}
    (hab : WalkWithin C S a b) (hbc : WalkWithin C S b c) :
    WalkWithin C S a c := by
  induction hab with
  | refl _ => exact hbc
  | step ha had hb htail ih => exact .step ha had hb (ih hbc)

theorem WalkWithin.symm {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {S : Set (Vertex Gate Lit Var Clause)}
    {a b : Vertex Gate Lit Var Clause}
    (h : WalkWithin C S a b) : WalkWithin C S b a := by
  induction h with
  | refl ha => exact .refl ha
  | step ha had hb htail ih =>
      exact WalkWithin.trans ih (.step hb (Adj.symm had) ha (.refl ha))

/-- Reverse an incidence walk, using symmetry of occurrence adjacency. -/
theorem Walk.symm {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {a b : Vertex Gate Lit Var Clause}
    (h : Walk C a b) : Walk C b a := by
  induction h with
  | refl => exact .refl _
  | step had htail ih =>
      exact Walk.trans ih (.step (Adj.symm had) (.refl _))

/-- A one-literal support has the canonical singleton form. -/
theorem support_singleton_shape {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate}
    (h : (support C g).card = 1) : ∃ l, support C g = {l} :=
  Finset.card_eq_one.mp h

/-- Every gate input of a support-one gate is supported by that same underlying
variable; positive child gates are themselves support-one. -/
theorem singleton_child {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g h : Gate} {v : Var}
    (hg : SingletonFor C v g) (hgh : Sum.inr h ∈ C.inputs g) :
    SingletonFor C v h := by
  have hsub := support_mono_input C hgh
  have hne := support_nonempty C h
  have hpos : 0 < (support C h).card := Finset.card_pos.mpr hne
  have hle := Finset.card_le_card hsub
  have hcardg := hg.1
  unfold SingletonFor at hcardg
  have hcardh : (support C h).card = 1 := by omega
  refine ⟨hcardh, ?_⟩
  · intro l hl
    exact hg.2 l (hsub hl)

/-- Singleton-supported gate outputs connect to their original variable through
the binary short clauses on a rank-decreasing input path. -/
theorem singleton_output_walk {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate} {v : Var}
    (hg : SingletonFor C v g) :
    Walk C (.original v) (.output g) := by
  classical
  suffices h : ∀ n g, C.rank g = n → SingletonFor C v g →
      Walk C (.original v) (.output g) by
    exact h (C.rank g) g rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro g hrank hsingle
      obtain ⟨s, hs⟩ := C.input_nonempty g
      cases s with
      | inl l =>
          have hl : l ∈ support C g :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Derives.literal hs⟩
          have hv := hsingle.2 l hl
          simpa [hv] using
            (Walk.step (Adj.shortLiteralInputSymm hs)
              (Walk.step (Adj.shortOutput hs) (Walk.refl _)))
      | inr h =>
          have hlt : C.rank h < n := by rw [← hrank]; exact C.rank_decreases hs
          have hh := singleton_child C hsingle hs
          have hrec := ih (C.rank h) hlt h rfl hh
          exact Walk.trans hrec (.step (Adj.shortGateInputSymm hs)
            (.step (Adj.shortOutput hs) (.refl _)))

/-- Singleton-supported gates connect to their base variable by a path
entirely contained in that variable's branch set. -/
theorem singleton_output_walk_within {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate} {v : Var}
    (hg : SingletonFor C v g) :
    WalkWithin C (variableBranch C v) (.original v) (.output g) := by
  classical
  suffices h : ∀ n g, C.rank g = n → SingletonFor C v g →
      WalkWithin C (variableBranch C v) (.original v) (.output g) by
    exact h (C.rank g) g rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro g hrank hsingle
      obtain ⟨s, hs⟩ := C.input_nonempty g
      cases s with
      | inl l =>
          have hl : l ∈ support C g :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Derives.literal hs⟩
          have hv := hsingle.2 l hl
          subst v
          have horig : Vertex.original (C.varOf l) ∈ variableBranch C (C.varOf l) := by
            simp [variableBranch]
          have hshort : Vertex.short g (.inl l) ∈
              variableBranch C (C.varOf l) := by
            change SingletonFor C (C.varOf l) g ∧ Sum.inl l ∈ C.inputs g
            exact ⟨hsingle, hs⟩
          have hout : Vertex.output g ∈ variableBranch C (C.varOf l) := by
            change SingletonFor C (C.varOf l) g
            exact hsingle
          exact .step horig (Adj.shortLiteralInputSymm hs) hshort
            (.step hshort (Adj.shortOutput hs) hout (.refl hout))
      | inr h =>
          have hlt : C.rank h < n := by rw [← hrank]; exact C.rank_decreases hs
          have hh := singleton_child C hsingle hs
          have hrec := ih (C.rank h) hlt h rfl hh
          have hshort : Vertex.short g (.inr h) ∈ variableBranch C v := by
            change SingletonFor C v g ∧ Sum.inr h ∈ C.inputs g
            exact ⟨hsingle, hs⟩
          have hchild : Vertex.output h ∈ variableBranch C v := by
            change SingletonFor C v h
            exact hh
          have hout : Vertex.output g ∈ variableBranch C v := by
            change SingletonFor C v g
            exact hsingle
          exact WalkWithin.trans hrec
            (.step hchild (Adj.shortGateInputSymm hs) hshort
              (.step hshort (Adj.shortOutput hs) hout (.refl hout)))

/-- Every vertex in a variable-side branch candidate is joined to its original
variable using actual binary and long Tseitin clause vertices. -/
theorem variable_branch_connected {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (v : Var) {n : Vertex Gate Lit Var Clause}
    (hn : n ∈ variableBranch C v) : Walk C (.original v) n := by
  cases n with
  | original w =>
      simp [variableBranch] at hn
      subst w
      exact .refl _
  | output g =>
      exact singleton_output_walk C (by simpa [variableBranch] using hn)
  | terminal c =>
      simp [variableBranch] at hn
  | long g =>
      have hg : SingletonFor C v g := by simpa [variableBranch] using hn
      exact Walk.trans (singleton_output_walk C hg)
        (.step (Adj.longOutputSymm g) (.refl _))
  | short g s =>
      have hs : SingletonFor C v g ∧ s ∈ C.inputs g := by
        simpa [variableBranch] using hn
      exact Walk.trans (singleton_output_walk C hs.1)
        (.step (Adj.shortOutputSymm hs.2) (.refl _))

theorem MultiReach.start_multi {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {g h : Gate}
    (p : MultiReach C g h) : MultiGate C g := by
  cases p with
  | refl hm => exact hm
  | step _ hm _ => exact hm

theorem multiReach_to_gateReach {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {g h : Gate}
    (p : MultiReach C g h) : GateReach C.inputs g h := by
  induction p with
  | refl _ => exact .refl _
  | @step g h k hgh _ _ ih => exact .step hgh ih

/-- A multi-support gate path gives a confined incidence path through the
corresponding binary short clauses. -/
theorem multiReach_walk_within {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} (c : Clause) {g h : Gate}
    (hr : GateReach C.inputs (C.root c) g) (p : MultiReach C g h) :
    WalkWithin C (clauseBranch C c) (.output g) (.output h) := by
  induction p with
  | @refl g hm =>
      have hg : GateReach C.inputs (C.root c) g := hr
      have hmem : Vertex.output g ∈ clauseBranch C c := ⟨hg, hm⟩
      exact .refl hmem
  | @step g h k hgh hmg phk ih =>
      have hreach : GateReach C.inputs (C.root c) h :=
        GateReach.trans hr (.step hgh (.refl h))
      have hmh := phk.start_multi
      have hgmem : Vertex.output g ∈ clauseBranch C c := ⟨hr, hmg⟩
      have hhmem : Vertex.output h ∈ clauseBranch C c := ⟨hreach, hmh⟩
      have hs_mem : Vertex.short g (.inr h) ∈ clauseBranch C c :=
        ⟨hr, hmg, hgh⟩
      exact .step hgmem (Adj.shortOutputSymm hgh) hs_mem
        (.step hs_mem (Adj.shortGateInput hgh) hhmem (ih hreach))

/-- A multi-support gate path gives an incidence path through the corresponding
binary short clauses. -/
theorem multiReach_walk {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    {C : Circuit Gate Lit Var Clause} {g h : Gate}
    (p : MultiReach C g h) : Walk C (.output g) (.output h) := by
  induction p with
  | refl => exact .refl _
  | @step g h k hgh hgm hhk ih =>
      exact .step (Adj.shortOutputSymm hgh)
        (.step (Adj.shortGateInput hgh) ih)

/-- Every clause-side vertex is joined to its terminal clause by OR-gate paths;
the path explicitly traverses the short-clause vertex for each gate wire. -/
theorem clause_branch_connected {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) {n : Vertex Gate Lit Var Clause}
    (hn : n ∈ clauseBranch C c) : Walk C (.terminal c) n := by
  cases n with
  | original v => simp [clauseBranch] at hn
  | terminal d =>
      simp [clauseBranch] at hn
      subst d
      exact .refl _
  | output g =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn
      obtain ⟨hreach, hmulti⟩ := hn
      have hrestricted := reach_to_multi C hreach hmulti
      exact Walk.trans (Walk.step (Adj.terminalRoot c) (.refl _))
        (multiReach_walk hrestricted)
  | long g =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn
      obtain ⟨hreach, hmulti⟩ := hn
      have hrestricted := reach_to_multi C hreach hmulti
      exact Walk.trans (Walk.trans (Walk.step (Adj.terminalRoot c) (.refl _))
        (multiReach_walk hrestricted)) (.step (Adj.longOutputSymm g) (.refl _))
  | short g s =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn
      obtain ⟨hreach, hmulti, hs⟩ := hn
      have hrestricted := reach_to_multi C hreach hmulti
      exact Walk.trans (Walk.trans (Walk.step (Adj.terminalRoot c) (.refl _))
        (multiReach_walk hrestricted)) (.step (Adj.shortOutputSymm hs) (.refl _))

theorem variable_branch_connected_within {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (v : Var)
    {n : Vertex Gate Lit Var Clause} (hn : n ∈ variableBranch C v) :
    WalkWithin C (variableBranch C v) (.original v) n := by
  cases n with
  | original w =>
      have hw : w = v := by simpa [variableBranch] using hn
      subst w
      exact .refl (by simp [variableBranch])
  | output g =>
      exact singleton_output_walk_within C (by simpa [variableBranch] using hn)
  | terminal c => simp [variableBranch] at hn
  | long g =>
      have hg : SingletonFor C v g := by simpa [variableBranch] using hn
      have hwalk := singleton_output_walk_within C hg
      have hlong : Vertex.long g ∈ variableBranch C v := by
        change SingletonFor C v g
        exact hg
      exact WalkWithin.trans hwalk
        (.step (by change SingletonFor C v g; exact hg)
          (Adj.longOutputSymm g) hlong (.refl hlong))
  | short g s =>
      have hs : SingletonFor C v g ∧ s ∈ C.inputs g := by
        simpa [variableBranch] using hn
      have hwalk := singleton_output_walk_within C hs.1
      have hshort : Vertex.short g s ∈ variableBranch C v := by
        change SingletonFor C v g ∧ s ∈ C.inputs g
        exact hs
      exact WalkWithin.trans hwalk
        (.step (by change SingletonFor C v g; exact hs.1)
          (Adj.shortOutputSymm hs.2) hshort (.refl hshort))

theorem clause_branch_connected_within {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause)
    {n : Vertex Gate Lit Var Clause} (hn : n ∈ clauseBranch C c) :
    WalkWithin C (clauseBranch C c) (.terminal c) n := by
  cases n with
  | original v => simp [clauseBranch] at hn
  | terminal d =>
      have hd : d = c := by simpa [clauseBranch] using hn
      subst d
      exact .refl (by simp [clauseBranch])
  | output g =>
      have hg : GateReach C.inputs (C.root c) g ∧ MultiGate C g := by
        simpa [clauseBranch] using hn
      have p := reach_to_multi C hg.1 hg.2
      have hroot : Vertex.output (C.root c) ∈ clauseBranch C c := by
        exact ⟨.refl _, p.start_multi⟩
      exact .step (by simp [clauseBranch]) (Adj.terminalRoot c) hroot
        (multiReach_walk_within (C := C) c (.refl _) p)
  | long g =>
      have hg : GateReach C.inputs (C.root c) g ∧ MultiGate C g := by
        simpa [clauseBranch] using hn
      have p := reach_to_multi C hg.1 hg.2
      have hroot : Vertex.output (C.root c) ∈ clauseBranch C c :=
        ⟨.refl _, p.start_multi⟩
      have hgate : Vertex.output g ∈ clauseBranch C c := ⟨hg.1, hg.2⟩
      have hlong : Vertex.long g ∈ clauseBranch C c := ⟨hg.1, hg.2⟩
      exact WalkWithin.trans
        (.step (by simp [clauseBranch]) (Adj.terminalRoot c) hroot
          (multiReach_walk_within (C := C) c (.refl _) p))
        (.step hgate (Adj.longOutputSymm g) hlong (.refl hlong))
  | short g s =>
      have hg : GateReach C.inputs (C.root c) g ∧ MultiGate C g ∧
          s ∈ C.inputs g := by
        simpa [clauseBranch] using hn
      have p := reach_to_multi C hg.1 hg.2.1
      have hroot : Vertex.output (C.root c) ∈ clauseBranch C c :=
        ⟨.refl _, p.start_multi⟩
      have hgate : Vertex.output g ∈ clauseBranch C c := ⟨hg.1, hg.2.1⟩
      have hshort : Vertex.short g s ∈ clauseBranch C c := hg
      exact WalkWithin.trans
        (.step (by simp [clauseBranch]) (Adj.terminalRoot c) hroot
          (multiReach_walk_within (C := C) c (.refl _) p))
        (.step hgate (Adj.shortOutputSymm hg.2.2) hshort (.refl hshort))

/-- A multi-support gate cannot be reached from two distinct clause roots when
their source clauses share at most one signed literal. -/
theorem multi_gate_owner_unique {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {c d : Clause} {g : Gate}
    (hc : GateReach C.inputs (C.root c) g)
    (hd : GateReach C.inputs (C.root d) g) (hm : MultiGate C g) : c = d := by
  classical
  by_contra hne
  have hsub : support C g ⊆ support C (C.root c) ∩ support C (C.root d) := by
    intro l hl
    exact Finset.mem_inter.mpr
      ⟨support_mono_reach C hc hl, support_mono_reach C hd hl⟩
  have hintcard : (support C (C.root c) ∩ support C (C.root d)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl m hm'
    have hld := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).1).2
    have hrd := (Finset.mem_filter.mp (Finset.mem_inter.mp hl).2).2
    have hmd := (Finset.mem_filter.mp (Finset.mem_inter.mp hm').1).2
    have hmr := (Finset.mem_filter.mp (Finset.mem_inter.mp hm').2).2
    exact C.linearOverlap c d hne l m hld hrd hmd hmr
  have hsize := Finset.card_le_card hsub
  unfold MultiGate at hm
  omega

/-- Clause-side branch sets are pairwise disjoint. -/
theorem clause_branches_disjoint {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {c d : Clause} (hne : c ≠ d) :
    Disjoint (clauseBranch C c) (clauseBranch C d) := by
  rw [Set.disjoint_left]
  intro n hn hc
  cases n with
  | original v => simp [clauseBranch] at hn
  | terminal e =>
      simp [clauseBranch] at hn hc
      exact hne (hn.symm.trans hc)
  | output g =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn hc
      exact hne (multi_gate_owner_unique C hn.1 hc.1 hn.2)
  | long g =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn hc
      exact hne (multi_gate_owner_unique C hn.1 hc.1 hn.2)
  | short g s =>
      simp only [clauseBranch, Set.mem_setOf_eq] at hn hc
      exact hne (multi_gate_owner_unique C hn.1 hc.1 hn.2.1)

/-- Variable-side branch sets are pairwise disjoint. -/
theorem variable_branches_disjoint {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {v w : Var} (hvw : v ≠ w) :
    Disjoint (variableBranch C v) (variableBranch C w) := by
  rw [Set.disjoint_left]
  intro n hv hw
  cases n with
  | original x =>
      simp [variableBranch] at hv hw
      exact hvw (hv.symm.trans hw)
  | output g =>
      simp only [variableBranch, Set.mem_setOf_eq] at hv hw
      obtain ⟨l, hl⟩ := support_nonempty C g
      exact hvw ((hv.2 l hl).symm.trans (hw.2 l hl))
  | terminal c => simp [variableBranch] at hv
  | long g =>
      simp only [variableBranch, Set.mem_setOf_eq] at hv hw
      obtain ⟨l, hl⟩ := support_nonempty C g
      exact hvw ((hv.2 l hl).symm.trans (hw.2 l hl))
  | short g s =>
      simp only [variableBranch, Set.mem_setOf_eq] at hv hw
      obtain ⟨l, hl⟩ := support_nonempty C g
      exact hvw ((hv.1.2 l hl).symm.trans (hw.1.2 l hl))

/-- Every variable-side branch set is disjoint from every clause-side set. -/
theorem variable_clause_branches_disjoint {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (v : Var) (c : Clause) :
    Disjoint (variableBranch C v) (clauseBranch C c) := by
  rw [Set.disjoint_left]
  intro n hv hc
  cases n with
  | original x => simp [clauseBranch] at hc
  | terminal d => simp [variableBranch] at hv
  | output g =>
      simp only [variableBranch, clauseBranch, Set.mem_setOf_eq] at hv hc
      have hcard : (support C g).card = 1 := hv.1
      unfold MultiGate at hc
      omega
  | long g =>
      simp only [variableBranch, clauseBranch, Set.mem_setOf_eq] at hv hc
      have hcard : (support C g).card = 1 := hv.1
      unfold MultiGate at hc
      omega
  | short g s =>
      simp only [variableBranch, clauseBranch, Set.mem_setOf_eq] at hv hc
      have hcard : (support C g).card = 1 := hv.1.1
      unfold MultiGate at hc
      omega


/-- Membership in the support set is exactly the actual input derivation relation. -/
theorem derives_mem_support {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate} {l : Lit}
    (h : Derives C.inputs g l) : l ∈ support C g := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem support_mem_derives {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate} {l : Lit}
    (h : l ∈ support C g) : Derives C.inputs g l := by
  classical
  exact (Finset.mem_filter.mp h).2

/-- If a support-one gate supports `l`, its support is exactly `{l}`. -/
theorem support_eq_singleton {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {g : Gate} {l : Lit}
    (hcard : (support C g).card = 1) (hl : l ∈ support C g) :
    support C g = {l} := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  have hlm : l = m := by
    have : l ∈ ({m} : Finset Lit) := by simpa [hm] using hl
    simpa using this
  rw [hm, hlm.symm]

/-- Starting at a multi-support gate and following an actual input derivation to
an original literal must cross from the clause side to that literal's variable
branch. The crossing edge is a short binary clause or its gate-output incidence. -/
theorem multigate_occurrence_crossing {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) {g : Gate} {l : Lit}
    (hg : GateReach C.inputs (C.root c) g) (hm : MultiGate C g)
    (hder : Derives C.inputs g l) :
    ∃ a b, a ∈ clauseBranch C c ∧ b ∈ variableBranch C (C.varOf l) ∧ Adj C a b := by
  classical
  refine Derives.rec
    (motive := fun g l _ =>
      GateReach C.inputs (C.root c) g → MultiGate C g →
        ∃ a b, a ∈ clauseBranch C c ∧
          b ∈ variableBranch C (C.varOf l) ∧ Adj C a b)
    ?_ ?_ hder hg hm
  · intro g l hin hg hm
    refine ⟨.short g (.inl l), .original (C.varOf l), ?_, ?_, Adj.shortLiteralInput hin⟩
    · exact ⟨hg, hm, hin⟩
    · rfl
  · intro g h l hin hchild ih hg hm
    by_cases hhm : MultiGate C h
    · have hreach : GateReach C.inputs (C.root c) h :=
        GateReach.trans hg (.step hin (.refl h))
      exact ih hreach hhm
    · have hl : l ∈ support C h := derives_mem_support C hchild
      have hne := support_nonempty C h
      have hpos : 0 < (support C h).card := Finset.card_pos.mpr hne
      have hlt : (support C h).card < 2 := by
        unfold MultiGate at hhm
        omega
      have hcard : (support C h).card = 1 := by omega
      have heq : support C h = {l} := support_eq_singleton C hcard hl
      have hsingle : SingletonFor C (C.varOf l) h := by
        refine ⟨?_, ?_⟩
        · simp [heq]
        · intro m hm
          simp only [heq, Finset.mem_singleton] at hm
          simpa [hm]
      refine ⟨.short g (.inr h), .output h, ?_, ?_, Adj.shortGateInput hin⟩
      · exact ⟨hg, hm, hin⟩
      · exact hsingle

/-- Each literal in a source clause gives an edge between the constructed
clause-side and variable-side branch sets. -/
theorem clause_variable_adjacency {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) {l : Lit}
    (hl : l ∈ clauseSupport C c) :
    ∃ a b, a ∈ clauseBranch C c ∧
      b ∈ variableBranch C (C.varOf l) ∧ Adj C a b := by
  have hder : Derives C.inputs (C.root c) l := support_mem_derives C hl
  by_cases hm : MultiGate C (C.root c)
  · exact multigate_occurrence_crossing C c (.refl _) hm hder
  · have hne := support_nonempty C (C.root c)
    have hpos : 0 < (support C (C.root c)).card := Finset.card_pos.mpr hne
    have hlt : (support C (C.root c)).card < 2 := by
      unfold MultiGate at hm
      omega
    have hcard : (support C (C.root c)).card = 1 := by omega
    have hlmem : l ∈ support C (C.root c) := hl
    have heq := support_eq_singleton C hcard hlmem
    have hsingle : SingletonFor C (C.varOf l) (C.root c) := by
      refine ⟨?_, ?_⟩
      · simp [heq]
      · intro m hm'
        simp only [heq, Finset.mem_singleton] at hm'
        simpa [hm']
    refine ⟨.terminal c, .output (C.root c), ?_, ?_, Adj.terminalRoot c⟩
    · change c = c
      rfl
    · change SingletonFor C (C.varOf l) (C.root c)
      exact hsingle

/-- The source clause-variable incidence graph is a minor of the reduced
OR-Tseitin incidence graph: every source incidence is realized by a crossing
edge between disjoint connected branch sets. -/
theorem source_incidence_minor_certificate {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (c : Clause) (v : Var)
    (hinc : ∃ l, l ∈ clauseSupport C c ∧ C.varOf l = v) :
    ∃ a b, a ∈ clauseBranch C c ∧
      b ∈ variableBranch C v ∧ Adj C a b := by
  obtain ⟨l, hl, hv⟩ := hinc
  obtain ⟨a, b, ha, hb, hab⟩ := clause_variable_adjacency C c hl
  refine ⟨a, b, ha, ?_, hab⟩
  simpa [hv] using hb

/-- A complete branch-set certificate that the source clause-variable incidence
graph is a minor of this OR-Tseitin incidence graph. -/
structure SourceIncidenceMinorCertificate {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) : Prop where
  variable_nonempty : ∀ v, (variableBranch C v).Nonempty
  clause_nonempty : ∀ c, (clauseBranch C c).Nonempty
  variable_connected : ∀ v {a b}, a ∈ variableBranch C v →
    b ∈ variableBranch C v → Walk C a b
  clause_connected : ∀ c {a b}, a ∈ clauseBranch C c →
    b ∈ clauseBranch C c → Walk C a b
  variable_pairwise_disjoint : ∀ {v w}, v ≠ w →
    Disjoint (variableBranch C v) (variableBranch C w)
  clause_pairwise_disjoint : ∀ {c d}, c ≠ d →
    Disjoint (clauseBranch C c) (clauseBranch C d)
  opposite_sides_disjoint : ∀ v c,
    Disjoint (variableBranch C v) (clauseBranch C c)
  incidence_crossing : ∀ c v,
    (∃ l, l ∈ clauseSupport C c ∧ C.varOf l = v) →
    ∃ a b, a ∈ clauseBranch C c ∧ b ∈ variableBranch C v ∧ Adj C a b

/-- The source clause-variable incidence graph is a minor of the reduced
OR-Tseitin incidence graph, witnessed by disjoint connected branch sets. -/
theorem source_incidence_graph_is_minor {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) :
    SourceIncidenceMinorCertificate C := by
  constructor
  · intro v
    exact ⟨.original v, by simp [variableBranch]⟩
  · intro c
    exact ⟨.terminal c, by simp [clauseBranch]⟩
  · intro v a b ha hb
    exact Walk.trans (Walk.symm (variable_branch_connected C v ha))
      (variable_branch_connected C v hb)
  · intro c a b ha hb
    exact Walk.trans (Walk.symm (clause_branch_connected C c ha))
      (clause_branch_connected C c hb)
  · intro v w hvw
    exact variable_branches_disjoint C hvw
  · intro c d hcd
    exact clause_branches_disjoint C hcd
  · exact variable_clause_branches_disjoint C
  · intro c v hinc
    obtain ⟨l, hl, hv⟩ := hinc
    obtain ⟨a, b, ha, hb, hab⟩ := clause_variable_adjacency C c hl
    exact ⟨a, b, ha, by simpa [hv] using hb, hab⟩

/-- Source clause-variable vertices, with clauses on the left and variables on
the right. -/
abbrev SourceVertex (Clause Var : Type*) := Clause ⊕ Var

/-- The source clause-variable incidence relation. -/
def SourceAdj {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) :
    SourceVertex Clause Var → SourceVertex Clause Var → Prop
  | .inl c, .inr v => ∃ l, l ∈ clauseSupport C c ∧ C.varOf l = v
  | .inr v, .inl c => ∃ l, l ∈ clauseSupport C c ∧ C.varOf l = v
  | _, _ => False

/-- The branch set assigned to a source vertex. -/
def sourceBranch {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) :
    SourceVertex Clause Var → Set (Vertex Gate Lit Var Clause)
  | .inl c => clauseBranch C c
  | .inr v => variableBranch C v

/-- Distinct source vertices receive disjoint branch sets. -/
theorem sourceBranch_disjoint {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) {u w : SourceVertex Clause Var}
    (huw : u ≠ w) : Disjoint (sourceBranch C u) (sourceBranch C w) := by
  cases u with
  | inl c =>
      cases w with
      | inl d =>
          exact clause_branches_disjoint C (by intro h; exact huw (congrArg Sum.inl h))
      | inr v => exact variable_clause_branches_disjoint C v c |>.symm
  | inr v =>
      cases w with
      | inl c => exact variable_clause_branches_disjoint C v c
      | inr w =>
          exact variable_branches_disjoint C (by intro h; exact huw (congrArg Sum.inr h))

theorem IndexWalkWithin.trans {T : Type*} {edge : T → T → Prop} {S : T → Prop}
    {a b c : T} (hab : IndexWalkWithin edge S a b)
    (hbc : IndexWalkWithin edge S b c) : IndexWalkWithin edge S a c := by
  induction hab with
  | refl _ => exact hbc
  | step ha hab hb htail ih => exact .step ha hab hb (ih hbc)

theorem IndexWalkWithin.mono {T : Type*} {edge : T → T → Prop}
    {S R : T → Prop} (hSR : ∀ t, S t → R t) {a b : T}
    (h : IndexWalkWithin edge S a b) : IndexWalkWithin edge R a b := by
  induction h with
  | refl ha => exact .refl (hSR _ ha)
  | step ha hab hb htail ih =>
      exact .step (hSR _ ha) hab (hSR _ hb) ih

/-- The bag induced on source vertices by intersecting their branch sets with
one target bag. -/
noncomputable def pullbackBag {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [Fintype T] [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var]
    [DecidableEq Clause] [DecidableEq (Vertex Gate Lit Var Clause)]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C))
    (t : T) : Finset (SourceVertex Clause Var) :=
  by
    classical
    exact Finset.univ.filter fun u =>
      ∃ x, x ∈ D.bag t ∧ x ∈ sourceBranch C u

/-- Pullback bags have no larger cardinality: disjoint branch sets inject into
the target bag by choosing one representative target vertex each. -/
theorem pullbackBag_card_le {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [Fintype T] [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var]
    [DecidableEq Clause] [DecidableEq (Vertex Gate Lit Var Clause)]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C))
    (t : T) : (pullbackBag C D t).card ≤ (D.bag t).card := by
  classical
  let f : SourceVertex Clause Var → Option (Vertex Gate Lit Var Clause) :=
    fun u => if h : ∃ x, x ∈ D.bag t ∧ x ∈ sourceBranch C u then
      some (Classical.choose h)
    else none
  let target : Finset (Option (Vertex Gate Lit Var Clause)) :=
    (D.bag t).image some
  have hmap : Set.MapsTo f (pullbackBag C D t) target := by
    intro u hu
    have h : ∃ x, x ∈ D.bag t ∧ x ∈ sourceBranch C u := by
      simpa [pullbackBag] using hu
    let x := Classical.choose h
    have hx := Classical.choose_spec h
    have hf : f u = some x := by simp [f, h, x]
    rw [hf]
    exact Finset.mem_image.mpr ⟨x, hx.1, rfl⟩
  have hinj : ((pullbackBag C D t : Finset (SourceVertex Clause Var)) :
      Set (SourceVertex Clause Var)).InjOn f := by
    intro u hu v hv hEq
    have hu' : ∃ x, x ∈ D.bag t ∧ x ∈ sourceBranch C u := by
      simpa [pullbackBag] using hu
    have hv' : ∃ y, y ∈ D.bag t ∧ y ∈ sourceBranch C v := by
      simpa [pullbackBag] using hv
    let x := Classical.choose hu'
    let y := Classical.choose hv'
    have hx := Classical.choose_spec hu'
    have hy := Classical.choose_spec hv'
    have hfx : f u = some x := by simp [f, hu', x]
    have hfy : f v = some y := by simp [f, hv', y]
    have hxy : x = y := Option.some.inj (hfx.symm.trans (hEq.trans hfy))
    have hyx : x ∈ sourceBranch C v := by
      rw [hxy]
      exact hy.2
    by_contra huv
    have hdisj : Disjoint (sourceBranch C u) (sourceBranch C v) :=
      sourceBranch_disjoint (C := C) (u := u) (w := v) huv
    have hnot : x ∉ sourceBranch C v := (Set.disjoint_left.mp hdisj) hx.2
    exact hnot hyx
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  have htarget : target.card = (D.bag t).card := by
    dsimp [target]
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact Option.some.inj hxy
  exact hcard.trans_eq htarget

/-- If a target vertex set is connected in the target graph, then the union of
its bag-occurrence subtrees is connected in the decomposition index tree. -/
theorem hitSet_running_intersection {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [Fintype T] [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var]
    [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C))
    (S : Set (Vertex Gate Lit Var Clause))
    {t s : T} {a b : Vertex Gate Lit Var Clause}
    (hwalk : WalkWithin C S a b)
    (hta : a ∈ D.bag t) (hsb : b ∈ D.bag s) :
    IndexWalkWithin D.tree.edge
      (fun q => ∃ x, x ∈ S ∧ x ∈ D.bag q) t s := by
  revert t s hta hsb
  induction hwalk with
  | @refl a ha =>
      intro t s hta hsb
      have hpath := D.running_intersection a t s hta hsb
      exact hpath.mono (fun q hq =>
        show ∃ x, x ∈ S ∧ x ∈ D.bag q from ⟨a, ha, hq⟩)
  | @step a b c ha hab hb htail ih =>
      intro t s hta hsb
      obtain ⟨q, haq, hbq⟩ := D.edge_covered hab
      have hleft := D.running_intersection a t q hta haq
      have hleft' := hleft.mono (fun r hr =>
        show ∃ x, x ∈ S ∧ x ∈ D.bag r from ⟨a, ha, hr⟩)
      exact IndexWalkWithin.trans hleft' (ih hbq hsb)

/-- A graph walk restricted to a vertex set. -/
inductive GraphWalkWithin {V : Type*} (adj : V → V → Prop) (S : V → Prop) :
    V → V → Prop
  | refl {a} : S a → GraphWalkWithin adj S a a
  | step {a b c} : S a → adj a b → S b →
      GraphWalkWithin adj S b c → GraphWalkWithin adj S a c

/-- Occurrence bags of a connected vertex set form a connected subtree of the
decomposition index tree. -/
theorem connectedSet_occurrence_connected {V T : Type*} [Fintype V] [Fintype T]
    [DecidableEq V] {adj : V → V → Prop}
    (D : FiniteTreeDecomposition V T adj) (S : V → Prop)
    {a b : V} {t s : T}
    (hwalk : GraphWalkWithin adj S a b)
    (hta : a ∈ D.bag t) (hsb : b ∈ D.bag s) :
    IndexWalkWithin D.tree.edge
      (fun q => ∃ x, S x ∧ x ∈ D.bag q) t s := by
  revert t s hta hsb
  induction hwalk with
  | @refl a ha =>
      intro t s hta hsb
      have hpath := D.running_intersection a t s hta hsb
      exact hpath.mono (fun q hq =>
        show ∃ x, S x ∧ x ∈ D.bag q from ⟨a, ha, hq⟩)
  | @step a b c ha hab hb htail ih =>
      intro t s hta hsb
      obtain ⟨q, haq, hbq⟩ := D.edge_covered hab
      have hleft := D.running_intersection a t q hta haq
      have hleft' := hleft.mono (fun r hr =>
        show ∃ x, S x ∧ x ∈ D.bag r from ⟨a, ha, hr⟩)
      exact IndexWalkWithin.trans hleft' (ih hbq hsb)

/-- Pairwise-intersecting connected sets force a large bag, assuming the
finite-subtree Helly property for this index tree. `htransversal` is the
bramble's lower bound on the size of any set meeting all its members. -/
theorem bramble_bag_lower_bound {V T I : Type*} [Fintype V] [Fintype T]
    [Fintype I] [DecidableEq V] {adj : V → V → Prop}
    (D : FiniteTreeDecomposition V T adj) (B : I → Finset V) (k : Nat)
    (hnonempty : ∀ i, (B i).Nonempty)
    (hconnected : ∀ i a b, a ∈ B i → b ∈ B i →
      GraphWalkWithin adj (fun v => v ∈ B i) a b)
    (hpairwise : ∀ i j, i ≠ j → ∃ v, v ∈ B i ∧ v ∈ B j)
    (htransversal : ∀ W : Finset V,
      (∀ i, ∃ v, v ∈ W ∧ v ∈ B i) → k ≤ W.card)
    (hhelly : ∀ (P : I → T → Prop),
      (∀ i, ∃ t, P i t) →
      (∀ i t s, P i t → P i s →
        IndexWalkWithin D.tree.edge (P i) t s) →
      (∀ i j, i ≠ j → ∃ t, P i t ∧ P j t) →
      ∃ t, ∀ i, P i t) :
    ∃ t, k ≤ (D.bag t).card := by
  let P : I → T → Prop := fun i t =>
    ∃ v, v ∈ B i ∧ v ∈ D.bag t
  have hPnonempty : ∀ i, ∃ t, P i t := by
    intro i
    obtain ⟨v, hv⟩ := hnonempty i
    obtain ⟨t, ht⟩ := D.vertex_covered v
    exact ⟨t, v, hv, ht⟩
  have hPconnected : ∀ i t s, P i t → P i s →
      IndexWalkWithin D.tree.edge (P i) t s := by
    intro i t s hpt hps
    obtain ⟨a, haB, hat⟩ := hpt
    obtain ⟨b, hbB, hbs⟩ := hps
    exact connectedSet_occurrence_connected D (fun v => v ∈ B i)
      (hconnected i a b haB hbB) hat hbs |>.mono (by
        intro q hq
        exact hq)
  have hPpairwise : ∀ i j, i ≠ j → ∃ t, P i t ∧ P j t := by
    intro i j hij
    obtain ⟨v, hvi, hvj⟩ := hpairwise i j hij
    obtain ⟨t, ht⟩ := D.vertex_covered v
    exact ⟨t, ⟨v, hvi, ht⟩, ⟨v, hvj, ht⟩⟩
  obtain ⟨t, ht⟩ := hhelly P hPnonempty hPconnected hPpairwise
  refine ⟨t, htransversal (D.bag t) ?_⟩
  intro i
  obtain ⟨v, hvB, hvt⟩ := ht i
  exact ⟨v, hvt, hvB⟩

/-- The explicit branch paths remain inside their assigned branch sets. -/
theorem sourceBranch_connected_within {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (u : SourceVertex Clause Var)
    {a b : Vertex Gate Lit Var Clause}
    (ha : a ∈ sourceBranch C u) (hb : b ∈ sourceBranch C u) :
    WalkWithin C (sourceBranch C u) a b := by
  cases u with
  | inl c =>
      have hA := clause_branch_connected_within C c (by simpa [sourceBranch] using ha)
      have hB := clause_branch_connected_within C c (by simpa [sourceBranch] using hb)
      exact WalkWithin.trans (WalkWithin.symm hA) hB
  | inr v =>
      have hA := variable_branch_connected_within C v (by simpa [sourceBranch] using ha)
      have hB := variable_branch_connected_within C v (by simpa [sourceBranch] using hb)
      exact WalkWithin.trans (WalkWithin.symm hA) hB

theorem sourceBranch_nonempty {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) (u : SourceVertex Clause Var) :
    (sourceBranch C u).Nonempty := by
  cases u with
  | inl c => exact ⟨.terminal c, by simp [sourceBranch, clauseBranch]⟩
  | inr v => exact ⟨.original v, by simp [sourceBranch, variableBranch]⟩

/-- Pull back a target tree decomposition along the OR-Tseitin branch sets.
The same index tree is retained, and each bag contains exactly the source
vertices whose branch set it meets. -/
noncomputable def pullbackDecomposition {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause] [Fintype T]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C)) :
    FiniteTreeDecomposition (SourceVertex Clause Var) T (SourceAdj C) where
  tree := D.tree
  bag := pullbackBag C D
  vertex_covered := by
    intro u
    obtain ⟨x, hx⟩ := sourceBranch_nonempty C u
    obtain ⟨t, ht⟩ := D.vertex_covered x
    exact ⟨t, by
      simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, ht, hx⟩⟩
  edge_covered := by
    intro u v huv
    cases u with
    | inl c =>
        cases v with
        | inl d => simp [SourceAdj] at huv
        | inr w =>
            obtain ⟨a, b, ha, hb, hab⟩ :=
              (source_incidence_graph_is_minor C).incidence_crossing c w huv
            obtain ⟨t, hta, htb⟩ := D.edge_covered hab
            exact ⟨t, by
              simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨a, hta, by simpa [sourceBranch] using ha⟩,
              by
              simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b, htb, by simpa [sourceBranch] using hb⟩⟩
    | inr w =>
        cases v with
        | inl c =>
            obtain ⟨a, b, ha, hb, hab⟩ :=
              (source_incidence_graph_is_minor C).incidence_crossing c w huv
            obtain ⟨t, hta, htb⟩ := D.edge_covered hab
            exact ⟨t, by
              simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨b, htb, by simpa [sourceBranch] using hb⟩,
              by
              simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨a, hta, by simpa [sourceBranch] using ha⟩⟩
        | inr z => simp [SourceAdj] at huv
  running_intersection := by
    intro u t s htu hus
    have htu' : ∃ x, x ∈ D.bag t ∧ x ∈ sourceBranch C u := by
      simpa [pullbackBag] using htu
    have hus' : ∃ y, y ∈ D.bag s ∧ y ∈ sourceBranch C u := by
      simpa [pullbackBag] using hus
    obtain ⟨x, hxt, hxu⟩ := htu'
    obtain ⟨y, hys, hyu⟩ := hus'
    have hpath := hitSet_running_intersection C D (sourceBranch C u)
      (sourceBranch_connected_within C u hxu hyu) hxt hys
    exact hpath.mono (fun q hq => by
      change u ∈ pullbackBag C D q
      simp only [pullbackBag, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with ⟨x, hxbranch, hxbag⟩
      exact ⟨x, hxbag, hxbranch⟩)

theorem treewidth_mem_decompositionWidths {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) : treewidth adj ∈ decompositionWidths adj := by
  classical
  exact Nat.find_spec (decompositionWidths_nonempty adj)

theorem treewidth_le_of_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} (D : FiniteDecompositionWitness V adj) :
    treewidth adj ≤ D.width := by
  classical
  unfold treewidth
  by_contra h
  have hlt : D.width < Nat.find (decompositionWidths_nonempty adj) :=
    Nat.lt_of_not_ge h
  exact (Nat.find_min (decompositionWidths_nonempty adj) hlt) ⟨D, rfl⟩

theorem pullback_bagCapacity_le {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause] [Fintype T]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C)) :
    bagCapacity (pullbackDecomposition C D) ≤ bagCapacity D := by
  unfold bagCapacity
  apply Finset.sup_le
  intro t ht
  have hupper : (D.bag t).card ≤ Finset.univ.sup (fun t => (D.bag t).card) :=
    Finset.le_sup (f := fun t => (D.bag t).card) ht
  exact (pullbackBag_card_le C D t).trans hupper

theorem pullback_decompositionWidth_le {Gate Lit Var Clause T : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause] [Fintype T]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause)
    (D : FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C)) :
    decompositionWidth (pullbackDecomposition C D) ≤ decompositionWidth D :=
  Nat.sub_le_sub_right (pullback_bagCapacity_le C D) 1

/-- The source clause-variable incidence graph has treewidth at most that of
the reduced OR-Tseitin incidence graph. -/
theorem source_treewidth_le_tseitin_treewidth {Gate Lit Var Clause : Type*}
    [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
    [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
    (C : Circuit Gate Lit Var Clause) :
    treewidth (SourceAdj C) ≤ treewidth (Adj C) := by
  classical
  obtain ⟨targetD, htarget⟩ := treewidth_mem_decompositionWidths (Adj C)
  letI := targetD.indexFintype
  let sourceD : FiniteTreeDecomposition (SourceVertex Clause Var) targetD.Index
      (SourceAdj C) := pullbackDecomposition C targetD.decomposition
  let sourceWitness : FiniteDecompositionWitness (SourceVertex Clause Var)
      (SourceAdj C) := ⟨targetD.Index, targetD.indexFintype, sourceD⟩
  have hsourceMin := treewidth_le_of_decomposition sourceWitness
  have hwidth : sourceWitness.width ≤ targetD.width := by
    dsimp [sourceWitness, FiniteDecompositionWitness.width]
    exact pullback_decompositionWidth_le C targetD.decomposition
  exact hsourceMin.trans (hwidth.trans (le_of_eq htarget))

namespace CycleGridFamily
def rowHom {n : ℕ} (i : Fin n) :
    SimpleGraph.cycleGraph n →g graph n where
  toFun j := (false, (i, j))
  map_rel' := by
    intro j k hjk
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hjk⟩)

def colHom {n : ℕ} (j : Fin n) :
    SimpleGraph.cycleGraph n →g graph n where
  toFun i := (true, (i, j))
  map_rel' := by
    intro i k hik
    exact Or.inr (Or.inr ⟨rfl, rfl, rfl, hik⟩)

inductive WalkAvoid {V : Type*} (G : SimpleGraph V) (deleted : V) :
    V → V → Prop
  | refl {a} : a ≠ deleted → WalkAvoid G deleted a a
  | step {a b c} : a ≠ deleted → G.Adj a b → b ≠ deleted →
      WalkAvoid G deleted b c → WalkAvoid G deleted a c

theorem WalkAvoid.trans {V : Type*} {G : SimpleGraph V} {deleted a b c}
    (hab : WalkAvoid G deleted a b) (hbc : WalkAvoid G deleted b c) :
    WalkAvoid G deleted a c := by
  induction hab with
  | refl _ => exact hbc
  | step ha had hb htail ih => exact .step ha had hb (ih hbc)

theorem WalkAvoid.symm {V : Type*} {G : SimpleGraph V} {deleted a b}
    (h : WalkAvoid G deleted a b) : WalkAvoid G deleted b a := by
  induction h with
  | refl ha => exact .refl ha
  | step ha had hb htail ih =>
      exact WalkAvoid.trans ih (.step hb had.symm ha (.refl ha))

theorem WalkAvoid.ofMapWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {deleted : W} {a b : V} (p : G.Walk a b)
    (havoid : ∀ v, f v ≠ deleted) :
    WalkAvoid H deleted (f a) (f b) := by
  induction p with
  | nil => exact .refl (havoid _)
  | cons had htail ih =>
      exact .step (havoid _) (f.map_adj had) (havoid _) ih

theorem matchingAdj {n : ℕ} (i j : Fin n) :
    (graph n).Adj (false, (i, j)) (true, (i, j)) := by
  simp [graph, adjacency]

theorem cycleWalkExists {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    Nonempty ((SimpleGraph.cycleGraph n).Walk i j) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (SimpleGraph.cycleGraph n).Connected :=
    ⟨SimpleGraph.cycleGraph_preconnected⟩
  exact hconn i j

def otherFin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem otherFin_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    otherFin hn i ≠ i := by
  by_cases h : i.val = 0
  · intro heq
    have hv := congrArg Fin.val heq
    simp [otherFin, h] at hv
  · intro heq
    have hv := congrArg Fin.val heq
    simp [otherFin, h] at hv
    exact h hv.symm

theorem rowWalkAvoid {n : ℕ} (hn : 0 < n) (d : Vertex n)
    (i j k : Fin n) (havoid : d.1 = true ∨ i ≠ d.2.1) :
    WalkAvoid (graph n) d (false, (i, j)) (false, (i, k)) := by
  have hmap : ∀ x : Fin n, rowHom i x ≠ d := by
    intro x heq
    rcases havoid with hs | hi
    · have hside : false = d.1 := congrArg Prod.fst heq
      have hbad : false = true := hside.trans hs
      exact Bool.noConfusion hbad
    · have hcoord : i = d.2.1 :=
        congrArg (fun v : Vertex n => v.2.1) heq
      exact hi hcoord
  exact WalkAvoid.ofMapWalk (rowHom i)
    (Classical.choice (cycleWalkExists hn j k)) hmap

theorem colWalkAvoid {n : ℕ} (hn : 0 < n) (d : Vertex n)
    (j i k : Fin n) (havoid : d.1 = false ∨ j ≠ d.2.2) :
    WalkAvoid (graph n) d (true, (i, j)) (true, (k, j)) := by
  have hmap : ∀ x : Fin n, colHom j x ≠ d := by
    intro x heq
    rcases havoid with hs | hj
    · have hside : true = d.1 := congrArg Prod.fst heq
      have hbad : true = false := hside.trans hs
      exact Bool.noConfusion hbad
    · have hcoord : j = d.2.2 :=
        congrArg (fun v : Vertex n => v.2.2) heq
      exact hj hcoord
  exact WalkAvoid.ofMapWalk (colHom j)
    (Classical.choice (cycleWalkExists hn i k)) hmap

theorem Rdeleted_toHub {n : ℕ} (hn : 3 ≤ n) (d : Vertex n)
    (hd : d.1 = false) (a : Vertex n) (ha : a ≠ d) :
    WalkAvoid (graph n) d a
      (false, (otherFin (by omega) d.2.1, (⟨0, by omega⟩ : Fin n))) := by
  let i₀ := otherFin (by omega) d.2.1
  let z : Fin n := ⟨0, by omega⟩
  have hi₀ : i₀ ≠ d.2.1 := otherFin_ne (by omega) d.2.1
  have hR : (false, (i₀, z)) ≠ d := by
    intro h
    have hi : i₀ = d.2.1 := congrArg (fun v : Vertex n => v.2.1) h
    exact hi₀ hi
  have hRj (j : Fin n) : (false, (i₀, j)) ≠ d := by
    intro h
    have hs := congrArg Prod.fst h
    rw [hd] at hs
    have hi : i₀ = d.2.1 := congrArg (fun v : Vertex n => v.2.1) h
    exact hi₀ hi
  have hC (i j : Fin n) : (true, (i, j)) ≠ d := by
    intro h
    have hs := congrArg Prod.fst h
    rw [hd] at hs
    cases hs
  have hrow (j : Fin n) :
      WalkAvoid (graph n) d (false, (i₀, j)) (false, (i₀, z)) :=
    rowWalkAvoid (by omega) d i₀ j z (Or.inr hi₀)
  have hcol (i j : Fin n) :
      WalkAvoid (graph n) d (true, (i, j)) (true, (i₀, j)) :=
    colWalkAvoid (by omega) d j i i₀ (Or.inl hd)
  rcases a with ⟨side, ⟨i, j⟩⟩
  cases side with
  | false =>
      have hmatch : WalkAvoid (graph n) d (false, (i, j)) (true, (i, j)) :=
        .step ha (matchingAdj i j) (hC i j) (.refl (hC i j))
      exact WalkAvoid.trans hmatch
        (WalkAvoid.trans (hcol i j)
          (WalkAvoid.trans
            (.step (hC i₀ j) (matchingAdj i₀ j).symm (hRj j) (.refl (hRj j)))
            (hrow j)))
  | true =>
      exact WalkAvoid.trans (hcol i j)
        (WalkAvoid.trans
          (.step (hC i₀ j) (matchingAdj i₀ j).symm (hRj j) (.refl (hRj j)))
          (hrow j))

theorem Cdeleted_toHub {n : ℕ} (hn : 3 ≤ n) (d : Vertex n)
    (hd : d.1 = true) (a : Vertex n) (ha : a ≠ d) :
    WalkAvoid (graph n) d a
      (false, ((⟨0, by omega⟩ : Fin n), otherFin (by omega) d.2.2)) := by
  let j₀ := otherFin (by omega) d.2.2
  let z : Fin n := ⟨0, by omega⟩
  have hj₀ : j₀ ≠ d.2.2 := otherFin_ne (by omega) d.2.2
  have hR (i j : Fin n) : (false, (i, j)) ≠ d := by
    intro h
    have hs := congrArg Prod.fst h
    rw [hd] at hs
    cases hs
  have hC (i : Fin n) : (true, (i, j₀)) ≠ d := by
    intro h
    have hj : j₀ = d.2.2 := congrArg (fun v : Vertex n => v.2.2) h
    exact hj₀ hj
  have hrow (i j : Fin n) :
      WalkAvoid (graph n) d (false, (i, j)) (false, (i, j₀)) :=
    rowWalkAvoid (by omega) d i j j₀ (Or.inl hd)
  have hcol (i : Fin n) :
      WalkAvoid (graph n) d (true, (i, j₀)) (true, (z, j₀)) :=
    colWalkAvoid (by omega) d j₀ i z (Or.inr hj₀)
  have hcolToHub (i : Fin n) :
      WalkAvoid (graph n) d (true, (i, j₀))
        (false, (z, j₀)) :=
    WalkAvoid.trans (hcol i)
      (.step (hC z) (matchingAdj z j₀).symm (hR z j₀)
        (.refl (hR z j₀)))
  rcases a with ⟨side, ⟨i, j⟩⟩
  cases side with
  | false =>
      exact WalkAvoid.trans (hrow i j)
        (WalkAvoid.trans
          (.step (hR i j₀) (matchingAdj i j₀) (hC i) (.refl (hC i)))
          (hcolToHub i))
  | true =>
      have hmatch : WalkAvoid (graph n) d (true, (i, j)) (false, (i, j)) :=
        .step ha (matchingAdj i j).symm (hR i j) (.refl (hR i j))
      exact WalkAvoid.trans hmatch
        (WalkAvoid.trans (hrow i j)
          (WalkAvoid.trans
            (.step (hR i j₀) (matchingAdj i j₀) (hC i) (.refl (hC i)))
            (hcolToHub i)))

/-- Deleting one graph vertex leaves a connected graph, expressed as an
avoiding walk between every pair of surviving vertices. -/
theorem deletion_connected {n : ℕ} (hn : 3 ≤ n) (d : Vertex n) :
    ∀ a b : Vertex n, a ≠ d → b ≠ d →
      WalkAvoid (graph n) d a b := by
  intro a b ha hb
  cases d with
  | mk side cell =>
      cases side with
      | false =>
          exact WalkAvoid.trans
            (Rdeleted_toHub hn (false, cell) rfl a ha)
            (WalkAvoid.symm (Rdeleted_toHub hn (false, cell) rfl b hb))
      | true =>
          exact WalkAvoid.trans
            (Cdeleted_toHub hn (true, cell) rfl a ha)
            (WalkAvoid.symm (Cdeleted_toHub hn (true, cell) rfl b hb))

noncomputable def walkToHub {n : ℕ} (hn : 3 ≤ n) (a : Vertex n) :
    (graph n).Walk a (false, ((⟨0, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) := by
  let z : Fin n := ⟨0, by omega⟩
  rcases a with ⟨side, ⟨i, j⟩⟩
  cases side with
  | false =>
      let prow : (graph n).Walk (false, (i, j)) (false, (i, z)) :=
        (Classical.choice (cycleWalkExists (by omega) j z)).map (rowHom i)
      let pmatch : (graph n).Walk (false, (i, z)) (true, (i, z)) :=
        .cons (matchingAdj i z) .nil
      let pcol : (graph n).Walk (true, (i, z)) (true, (z, z)) :=
        (Classical.choice (cycleWalkExists (by omega) i z)).map (colHom z)
      let pend : (graph n).Walk (true, (z, z)) (false, (z, z)) :=
        .cons (matchingAdj z z).symm .nil
      exact ((prow.append pmatch).append pcol).append pend
  | true =>
      let pfirst : (graph n).Walk (true, (i, j)) (false, (i, j)) :=
        .cons (matchingAdj i j).symm .nil
      let prow : (graph n).Walk (false, (i, j)) (false, (i, z)) :=
        (Classical.choice (cycleWalkExists (by omega) j z)).map (rowHom i)
      let pmatch : (graph n).Walk (false, (i, z)) (true, (i, z)) :=
        .cons (matchingAdj i z) .nil
      let pcol : (graph n).Walk (true, (i, z)) (true, (z, z)) :=
        (Classical.choice (cycleWalkExists (by omega) i z)).map (colHom z)
      let pend : (graph n).Walk (true, (z, z)) (false, (z, z)) :=
        .cons (matchingAdj z z).symm .nil
      exact pfirst.append (((prow.append pmatch).append pcol).append pend)

theorem connected {n : ℕ} (hn : 3 ≤ n) : (graph n).Connected := by
  let z : Fin n := ⟨0, by omega⟩
  letI : Nonempty (Vertex n) := ⟨(false, (z, z))⟩
  refine ⟨?_⟩
  intro a b
  exact ⟨(walkToHub hn a).append (walkToHub hn b).reverse⟩

def rowBand {n : ℕ} (i : Fin n) : Finset (Vertex n) :=
  (Finset.univ.image (fun j : Fin n => (false, (i, j)))) ∪
    (Finset.univ.image (fun j : Fin n => (true, (i, j))))

def colBand {n : ℕ} (j : Fin n) : Finset (Vertex n) :=
  Finset.univ.image (fun i : Fin n => (true, (i, j)))

private theorem rowBand_rowCoord {n : ℕ} (i : Fin n) {v : Vertex n}
    (hv : v ∈ rowBand i) : v.2.1 = i := by
  rcases Finset.mem_union.mp hv with hR | hC
  · rcases Finset.mem_image.mp hR with ⟨j, _, hj⟩
    exact (congrArg (fun x : Vertex n => x.2.1) hj).symm
  · rcases Finset.mem_image.mp hC with ⟨j, _, hj⟩
    exact (congrArg (fun x : Vertex n => x.2.1) hj).symm

private theorem colBand_colCoord {n : ℕ} (j : Fin n) {v : Vertex n}
    (hv : v ∈ colBand j) : v.2.2 = j := by
  rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
  exact (congrArg (fun x : Vertex n => x.2.2) hi).symm

theorem rowBands_disjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Disjoint (rowBand i) (rowBand j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((rowBand_rowCoord i hvi).symm.trans (rowBand_rowCoord j hvj))

theorem colBands_disjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Disjoint (colBand i) (colBand j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((colBand_colCoord i hvi).symm.trans (colBand_colCoord j hvj))

private theorem mapWalkSupportSubset {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (S : W → Prop)
    (hS : ∀ v, S (f v)) {a b : V} (p : G.Walk a b) :
    ∀ x, x ∈ (SimpleGraph.Walk.map f p).support → S x := by
  induction p with
  | nil =>
      rename_i u
      intro x hx
      have hx' : x = f u := by simpa using hx
      rw [hx']
      exact hS u
  | @cons a b c hab p ih =>
      intro x hx
      have hx' : x = f a ∨ x ∈ (SimpleGraph.Walk.map f p).support := by
        simpa only [SimpleGraph.Walk.map, SimpleGraph.Walk.support_cons,
          List.mem_cons] using hx
      rcases hx' with hx' | hx'
      · rw [hx']
        exact hS a
      · exact ih x hx'

private theorem rowCycleWithin {n : ℕ} (hn : 0 < n) (i j k : Fin n) :
    P06GridBramble.Within (graph n) (rowBand i)
      (false, (i, j)) (false, (i, k)) := by
  let p : (SimpleGraph.cycleGraph n).Walk j k :=
    Classical.choice (cycleWalkExists hn j k)
  have hS : ∀ x : Fin n, rowHom i x ∈ rowBand i := by
    intro x
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨x, Finset.mem_univ _, rfl⟩
  refine ⟨SimpleGraph.Walk.map (rowHom i) p, ?_⟩
  intro x hx
  exact mapWalkSupportSubset (rowHom i) (fun x => x ∈ rowBand i) hS p x hx

private theorem colCycleWithin {n : ℕ} (hn : 0 < n) (j i k : Fin n) :
    P06GridBramble.Within (graph n) (colBand j)
      (true, (i, j)) (true, (k, j)) := by
  let p : (SimpleGraph.cycleGraph n).Walk i k :=
    Classical.choice (cycleWalkExists hn i k)
  have hS : ∀ x : Fin n, colHom j x ∈ colBand j := by
    intro x
    apply Finset.mem_image.mpr
    exact ⟨x, Finset.mem_univ _, rfl⟩
  refine ⟨SimpleGraph.Walk.map (colHom j) p, ?_⟩
  intro x hx
  exact mapWalkSupportSubset (colHom j) (fun x => x ∈ colBand j) hS p x hx

private theorem withinTrans {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {a b c : V}
    (h₁ : P06GridBramble.Within G S a b)
    (h₂ : P06GridBramble.Within G S b c) :
    P06GridBramble.Within G S a c := by
  rcases h₁ with ⟨p, hp⟩
  rcases h₂ with ⟨q, hq⟩
  refine ⟨p.append q, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_append] at hv
  rcases List.mem_append.mp hv with hp' | hq'
  · exact hp v hp'
  · exact hq v (List.mem_of_mem_tail hq')

private theorem withinSymm {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {a b : V}
    (h : P06GridBramble.Within G S a b) :
    P06GridBramble.Within G S b a := by
  rcases h with ⟨p, hp⟩
  refine ⟨p.reverse, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_reverse] at hv
  exact hp v (List.mem_reverse.mp hv)

private theorem matchingWithinRow {n : ℕ} (i j : Fin n) :
    P06GridBramble.Within (graph n) (rowBand i)
      (false, (i, j)) (true, (i, j)) := by
  refine ⟨.cons (matchingAdj i j) .nil, ?_⟩
  intro v hv
  have hv' : v = (false, (i, j)) ∨ v = (true, (i, j)) := by
    simpa [SimpleGraph.Walk.support_cons] using hv
  rcases hv' with h | h
  · subst v
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, rfl⟩
  · subst v
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, rfl⟩

private theorem rowBand_toAnchor {n : ℕ} (hn : 0 < n) (i j : Fin n)
    {a : Vertex n} (ha : a ∈ rowBand i) :
    P06GridBramble.Within (graph n) (rowBand i) a (true, (i, j)) := by
  rcases Finset.mem_union.mp ha with hR | hC
  · rcases Finset.mem_image.mp hR with ⟨k, _, rfl⟩
    exact withinTrans (rowCycleWithin hn i k j) (matchingWithinRow i j)
  · rcases Finset.mem_image.mp hC with ⟨k, _, rfl⟩
    exact withinTrans (withinSymm (matchingWithinRow i k))
      (withinTrans (rowCycleWithin hn i k j) (matchingWithinRow i j))

private theorem colBand_toAnchor {n : ℕ} (hn : 0 < n) (j i : Fin n)
    {a : Vertex n} (ha : a ∈ colBand j) :
    P06GridBramble.Within (graph n) (colBand j) a (true, (i, j)) := by
  rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
  exact colCycleWithin hn j k i

noncomputable def crossBands {n : ℕ} (hn : 3 ≤ n) :
    P06GridBramble.CrossBands (graph n) n where
  row := rowBand
  col := colBand
  row_disjoint := rowBands_disjoint
  col_disjoint := colBands_disjoint
  row_connected := by
    intro i a b ha hb
    exact withinTrans (rowBand_toAnchor (by omega) i
        (⟨0, by omega⟩ : Fin n) ha)
      (withinSymm (rowBand_toAnchor (by omega) i
        (⟨0, by omega⟩ : Fin n) hb))
  col_connected := by
    intro j a b ha hb
    exact withinTrans (colBand_toAnchor (by omega) j
        (⟨0, by omega⟩ : Fin n) ha)
      (withinSymm (colBand_toAnchor (by omega) j
        (⟨0, by omega⟩ : Fin n) hb))
  cross := by
    intro i j
    refine ⟨(true, (i, j)), ?_, ?_⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_univ _, rfl⟩

end CycleGridFamily
end P06OrTseitinGraph

namespace P06OrTseitinGraph

variable {Gate Lit Var Clause : Type*}
  [Fintype Gate] [Fintype Lit] [Fintype Var] [Fintype Clause]
  [DecidableEq Gate] [DecidableEq Lit] [DecidableEq Var] [DecidableEq Clause]
  (C : Circuit Gate Lit Var Clause)

theorem adj_actual {x y : Vertex Gate Lit Var Clause} (h : Adj C x y) :
    isActualVertex C x ∧ isActualVertex C y := by
  induction h <;> simp_all [isActualVertex]

theorem sourceBranch_actual {u : SourceVertex Clause Var} {x : Vertex Gate Lit Var Clause}
    (h : x ∈ sourceBranch C u) : isActualVertex C x := by
  cases x with
  | short g s =>
    cases u with
    | inl c => exact h.2.2
    | inr v => exact h.2
  | _ => trivial

variable {T : Type*} [Fintype T] (D : FiniteTreeDecomposition (ActualVertex C) T (actualAdj C))

/-- Temporary padding at a single tree node lets us reuse the branch-set
pullback. No width bound is asserted for the padded decomposition itself. -/
private noncomputable def paddedBag (root t : T) : Finset (Vertex Gate Lit Var Clause) := by
  classical
  exact Finset.univ.filter fun x => if hx : isActualVertex C x then
    (⟨x, hx⟩ : ActualVertex C) ∈ D.bag t else t = root

private theorem mem_padded_actual {root t : T} {x : Vertex Gate Lit Var Clause}
    (hx : isActualVertex C x) :
    x ∈ paddedBag C D root t ↔ (⟨x, hx⟩ : ActualVertex C) ∈ D.bag t := by
  simp [paddedBag, hx]

private noncomputable def paddedDecomposition (root : T) :
    FiniteTreeDecomposition (Vertex Gate Lit Var Clause) T (Adj C) where
  tree := D.tree
  bag := paddedBag C D root
  vertex_covered := by
    intro x
    by_cases hx : isActualVertex C x
    · obtain ⟨t, ht⟩ := D.vertex_covered ⟨x, hx⟩
      exact ⟨t, (mem_padded_actual C D hx).mpr ht⟩
    · exact ⟨root, by simp [paddedBag, hx]⟩
  edge_covered := by
    intro x y h
    obtain ⟨hx, hy⟩ := adj_actual C h
    have ha : actualAdj C ⟨x, hx⟩ ⟨y, hy⟩ := h
    obtain ⟨t, ht, hs⟩ := D.edge_covered ha
    exact ⟨t, (mem_padded_actual C D hx).mpr ht, (mem_padded_actual C D hy).mpr hs⟩
  running_intersection := by
    intro x t s ht hs
    by_cases hx : isActualVertex C x
    · exact (D.running_intersection ⟨x, hx⟩ t s ((mem_padded_actual C D hx).mp ht)
        ((mem_padded_actual C D hx).mp hs)).mono (fun _ h => (mem_padded_actual C D hx).mpr h)
    · have hts : t = s := by simp [paddedBag, hx] at ht hs; exact ht.trans hs.symm
      subst s
      exact .refl ht

/-- Pull an actual incidence decomposition back to the original clauses and
variables, without changing the index tree. -/
noncomputable def actualPullbackDecomposition :
    FiniteTreeDecomposition (SourceVertex Clause Var) T (SourceAdj C) :=
  pullbackDecomposition C (paddedDecomposition C D D.tree.isTree.connected.nonempty.some)

/-- Every hit comes from the actual bag, so padding cannot contribute even
one vertex to the source bag. -/
theorem mem_actualPullbackBag (t : T) (u : SourceVertex Clause Var) :
    u ∈ (actualPullbackDecomposition C D).bag t ↔
      ∃ x ∈ D.bag t, x.val ∈ sourceBranch C u := by
  classical
  simp only [actualPullbackDecomposition, pullbackDecomposition, pullbackBag,
    paddedDecomposition, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ht, hu⟩
    have hx := sourceBranch_actual C hu
    exact ⟨⟨x, hx⟩, (mem_padded_actual C D hx).mp ht, hu⟩
  · rintro ⟨x, ht, hu⟩
    exact ⟨x.val, (mem_padded_actual C D x.property).mpr ht, hu⟩

theorem actualPullbackBag_card_le (t : T) :
    ((actualPullbackDecomposition C D).bag t).card ≤ (D.bag t).card := by
  classical
  let B := (actualPullbackDecomposition C D).bag t
  have rep (u : ↥B) : ∃ x : ↥(D.bag t), x.val.val ∈ sourceBranch C u.val := by
    obtain ⟨x, hx, hu⟩ := (mem_actualPullbackBag C D t u.val).mp u.property
    exact ⟨⟨x, hx⟩, hu⟩
  choose f hf using rep
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (sourceBranch_disjoint C hne) (hf u) (huv.symm ▸ hf v)
  simpa [B] using Fintype.card_le_of_injective f hinj

theorem actualPullback_decompositionWidth_le :
    decompositionWidth (actualPullbackDecomposition C D) ≤ decompositionWidth D := by
  apply Nat.sub_le_sub_right
  unfold bagCapacity
  apply Finset.sup_le
  intro t ht
  exact (actualPullbackBag_card_le C D t).trans (Finset.le_sup (f := fun i => (D.bag i).card) ht)

/-- Source incidence treewidth is bounded by that of the emitted OR-Tseitin
incidence graph, with no vertices for nonexistent short clauses. -/
theorem source_treewidth_le_actual_treewidth :
    treewidth (SourceAdj C) ≤ treewidth (actualAdj C) := by
  obtain ⟨target, htarget⟩ := treewidth_mem_decompositionWidths (actualAdj C)
  let := target.indexFintype
  let source : FiniteDecompositionWitness (SourceVertex Clause Var) (SourceAdj C) :=
    ⟨target.Index, target.indexFintype, actualPullbackDecomposition C target.decomposition⟩
  exact (treewidth_le_of_decomposition source).trans
    ((actualPullback_decompositionWidth_le C target.decomposition).trans_eq htarget)


end P06OrTseitinGraph

namespace P06OrTseitinGraph

open SimpleGraph

/-- Translate the decomposition's internal walk to a Mathlib walk without
changing the vertices or leaving the predicate. -/
theorem indexWalkWithin_as_walk {T : Type} [Fintype T]
    (tree : FiniteTreeIndex T) (P : T → Prop) {a b : T}
    (h : IndexWalkWithin tree.edge P a b) :
    ∃ p : tree.graph.Walk a b, ∀ x ∈ p.support, P x := by
  induction h with
  | refl ha => exact ⟨.nil, by simpa using ha⟩
  | @step a b c ha hab hb htail ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨.cons ((tree.edge_iff a b).mp hab) p, ?_⟩
      intro x hx
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact hp x hx

/-- Tree Helly follows from the actual `IsTree` field of the decomposition;
it is not an additional hypothesis. -/
theorem indexTree_helly {T I : Type} [Fintype T] [Fintype I]
    (tree : FiniteTreeIndex T) (P : I → T → Prop)
    (hne : ∀ i, ∃ t, P i t)
    (hc : ∀ i a b, P i a → P i b → IndexWalkWithin tree.edge (P i) a b)
    (hp : ∀ i j, i ≠ j → ∃ t, P i t ∧ P j t) :
    ∃ t, ∀ i, P i t := by
  apply tree_helly tree.isTree P hne _ hp
  intro i a b ha hb
  exact indexWalkWithin_as_walk tree (P i) (hc i a b ha hb)

theorem bramble_bag_lower_bound_unconditional {V T I : Type} [Fintype V] [Fintype T]
    [Fintype I] [DecidableEq V] {adj : V → V → Prop}
    (D : FiniteTreeDecomposition V T adj) (B : I → Finset V) (k : ℕ)
    (hnonempty : ∀ i, (B i).Nonempty)
    (hconnected : ∀ i a b, a ∈ B i → b ∈ B i →
      GraphWalkWithin adj (fun v => v ∈ B i) a b)
    (hpairwise : ∀ i j, i ≠ j → ∃ v, v ∈ B i ∧ v ∈ B j)
    (htransversal : ∀ W : Finset V,
      (∀ i, ∃ v, v ∈ W ∧ v ∈ B i) → k ≤ W.card) :
    ∃ t, k ≤ (D.bag t).card := by
  exact bramble_bag_lower_bound D B k hnonempty hconnected hpairwise htransversal
    (indexTree_helly D.tree)

theorem graphWalkWithin_of_walk {V : Type} {G : SimpleGraph V} {S : V → Prop}
    {a b : V} (p : G.Walk a b) (h : ∀ x ∈ p.support, S x) :
    GraphWalkWithin G.Adj S a b := by
  induction p with
  | nil => exact .refl (h _ (by simp))
  | @cons a b c hadj p ih =>
      have ha : S a := h a (by simp)
      have hp : ∀ x ∈ p.support, S x := fun x hx => h x (by simp [hx])
      have hb : S b := hp b p.start_mem_support
      exact .step ha hadj hb (ih hp)

/-- Every decomposition of a graph with n cross bands has a bag of size n. -/
theorem crossBands_bag_lower_bound {V T : Type} [Fintype V] [Fintype T]
    [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    (C : P06GridBramble.CrossBands G n) (D : FiniteTreeDecomposition V T G.Adj) :
    ∃ t, n ≤ (D.bag t).card := by
  apply bramble_bag_lower_bound_unconditional D (P06GridBramble.crossSet C) n
  · exact P06GridBramble.cross_nonempty C
  · intro i a b ha hb
    obtain ⟨p, hp⟩ := P06GridBramble.cross_connected C i a b ha hb
    exact graphWalkWithin_of_walk p hp
  · intro i j _
    exact P06GridBramble.crosses_intersect C i j
  · exact P06GridBramble.transversal_card C

end P06OrTseitinGraph
/-!
A simple-graph Tseitin core for the vertex-deletion minimality argument.
-/
namespace P06TseitinDeletion

open SimpleGraph

/-- The mod-two edge multiplicity of a walk. -/
def walkFlow {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (e : Sym2 V) : F2 := (p.edges.count e : F2)

theorem localSum_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : Sym2 V → F2) (v : V) :
    localSum G (fun e => x e + y e) v = localSum G x v + localSum G y v := by
  simp [localSum, Finset.sum_add_distrib]

theorem localSum_edgeIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) (v : V) :
    localSum G (fun f => if f = e then (1 : F2) else 0) v =
      if e ∈ incidentFinset G v then 1 else 0 := by
  classical
  simp [localSum, incidentFinset, Finset.sum_ite_eq']

theorem walkFlow_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (h : G.Adj a b) (p : G.Walk b c) (e : Sym2 V) :
    walkFlow (.cons h p) e = (if e = s(a, b) then (1 : F2) else 0) + walkFlow p e := by
  by_cases he : e = s(a, b)
  · simp [walkFlow, he, add_comm]
  · have he' : s(a, b) ≠ e := fun h' => he h'.symm
    simp [walkFlow, he, he', add_comm]

theorem localSum_walkFlow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (w : V) :
    localSum G (walkFlow p) w = (if a = w then 1 else 0) + (if b = w then 1 else 0) := by
  induction p with
  | @nil u =>
      have hzero : walkFlow (Walk.nil : G.Walk u u) = 0 := by
        funext e
        simp [walkFlow]
      simp [localSum, hzero, ZModModule.add_self]
  | @cons a b c h p ih =>
      rw [show walkFlow (.cons h p) =
        fun e => (if e = s(a, b) then (1 : F2) else 0) + walkFlow p e by
          funext e; exact walkFlow_cons h p e]
      rw [localSum_add, localSum_edgeIndicator, ih]
      have hab : a ≠ b := G.ne_of_adj h
      simp only [incidentFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        G.mk'_mem_incidenceSet_iff, h]
      by_cases hwa : w = a
      · subst w
        simp [hab, hab.symm]
      · by_cases hwb : w = b
        · subst w
          let X : F2 := if c = b then 1 else 0
          have h11 : (1 : F2) + 1 = 0 := by decide
          have hcalc : (1 : F2) + (1 + X) = X := by
            calc
              (1 : F2) + (1 + X) = (1 + 1) + X := by rw [← add_assoc]
              _ = X := by rw [h11]; simp
          simpa [hab] using hcalc
        · have hwa' : a ≠ w := fun heq => hwa heq.symm
          have hwb' : b ≠ w := fun heq => hwb heq.symm
          simp [hwa, hwb, hwa', hwb']

def pathEnd {V : Type*} (charge : V → F2) (root u : V) : V :=
  if charge u = 0 then u else root

noncomputable def parityPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (charge : V → F2) (root : V)
    (hpaths : ∀ u, charge u ≠ 0 → Nonempty (G.Walk u root)) (u : V) :
    G.Walk u (pathEnd charge root u) := by
  classical
  by_cases hzero : charge u = 0
  · simpa [pathEnd, hzero] using (Walk.nil : G.Walk u u)
  · simpa [pathEnd, hzero] using Classical.choice (hpaths u hzero)

noncomputable def paritySolution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (root : V)
    (hpaths : ∀ u, charge u ≠ 0 → Nonempty (G.Walk u root)) (e : Sym2 V) : F2 :=
  ∑ u : V, charge u * walkFlow (parityPath charge root hpaths u) e

theorem paritySolution_satisfies {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (root : V)
    (hpaths : ∀ u, charge u ≠ 0 → Nonempty (G.Walk u root))
    (hsum : (∑ u : V, charge u) = 0) :
    ∀ w, localSum G (paritySolution G charge root hpaths) w = charge w := by
  classical
  intro w
  unfold localSum paritySolution
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hpath (u : V) :
      (incidentFinset G w).sum (walkFlow (parityPath charge root hpaths u)) =
        (if u = w then 1 else 0) +
          (if pathEnd charge root u = w then 1 else 0) := by
    simpa [localSum] using
      (localSum_walkFlow (parityPath charge root hpaths u) w)
  simp_rw [hpath]
  have hend (u : V) :
      charge u * (if pathEnd charge root u = w then 1 else 0) =
        (if root = w then charge u else 0) := by
    by_cases hzero : charge u = 0
    · simp [pathEnd, hzero]
    · simp [pathEnd, hzero]
  simp_rw [mul_add, hend]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', hsum]

theorem sum_incidenceMatrix_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : Sym2 V) :
    (∑ v : V, G.incMatrix F2 v e) = 0 := by
  classical
  by_cases he : e ∈ G.edgeSet
  · rw [G.sum_incMatrix_apply_of_mem_edgeSet he]
    decide
  · rw [G.sum_incMatrix_apply_of_notMem_edgeSet he]

theorem sum_localSum_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : Sym2 V → F2) :
    (∑ v : V, localSum G x v) = 0 := by
  classical
  unfold localSum incidentFinset
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  have hpoint : ∀ v : V,
      (if e ∈ G.incidenceSet v then x e else 0) =
        x e * G.incMatrix F2 v e := by
    intro v
    split_ifs with h
    · simp [SimpleGraph.incMatrix, h]
    · simp [SimpleGraph.incMatrix, h]
  rw [Finset.sum_congr rfl (fun v hv => hpoint v), ← Finset.mul_sum,
    sum_incidenceMatrix_zero]
  simp

theorem localSum_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : Sym2 V → F2) (v : V)
    (hxy : ∀ e ∈ incidentFinset G v, x e = y e) :
    localSum G x v = localSum G y v := by
  unfold localSum
  apply Finset.sum_congr rfl
  intro e he
  exact hxy e he

noncomputable def fixedBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (row : Sym2 V → F2) (e : Sym2 V) : F2 := by
  classical
  exact if e ∈ G.incidenceSet v then row e else 0

noncomputable def adjustedCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (v : V) (row : Sym2 V → F2) (w : V) : F2 :=
  charge w + localSum G (fixedBoundary G v row) w +
    (if w = v then charge v + localSum G (fixedBoundary G v row) v else 0)

theorem walkFlow_zero_of_not_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    walkFlow p e = 0 := by
  induction p with
  | nil => simp [walkFlow]
  | @cons a b c h p ih =>
      have hnew : s(a, b) ∈ G.edgeSet := G.mem_edgeSet.mpr h
      have hne : e ≠ s(a, b) := fun heq => he (heq ▸ hnew)
      rw [walkFlow_cons]
      simp [hne, ih]

theorem paritySolution_zero_of_not_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (charge : V → F2) (root : V)
    (hpaths : ∀ u, charge u ≠ 0 → Nonempty (G.Walk u root))
    {e : Sym2 V} (he : e ∉ G.edgeSet) :
    paritySolution G charge root hpaths e = 0 := by
  classical
  unfold paritySolution
  apply Finset.sum_eq_zero
  intro u hu
  simp [walkFlow_zero_of_not_edge (parityPath charge root hpaths u) he]

/-- With the deleted vertex removed from the equations, a connected remainder
admits an assignment fixing the chosen bad local row and satisfying every
other vertex equation. -/
theorem vertex_deleted_even_system_solution {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (charge : V → F2) (v root : V) (row : Sym2 V → F2)
    (hodd : (∑ w : V, charge w) = 1)
    (hwrong : localSum G row v ≠ charge v)
    (hroot : root ≠ v)
    (hconnected : ∀ u w, u ≠ v → w ≠ v →
      Nonempty ((G.deleteIncidenceSet v).Walk u w)) :
    ∃ x : Sym2 V → F2,
      (∀ e ∈ incidentFinset G v, x e = row e) ∧
      (∀ w, w ≠ v → localSum G x w = charge w) := by
  classical
  let bnd := fixedBoundary G v row
  let d := adjustedCharge G charge v row
  have hbnd_row : localSum G bnd v = localSum G row v := by
    apply localSum_congr
    intro e he
    have hev : e ∈ G.incidenceSet v := (Finset.mem_filter.mp he).2
    simp [bnd, fixedBoundary, hev]
  have hbnd_bad : localSum G bnd v ≠ charge v := by
    intro h
    exact hwrong (hbnd_row.symm.trans h)
  have hcharge_boundary : charge v + localSum G bnd v = 1 := by
    apply eq_one_of_ne_zero
    intro hzero
    apply hbnd_bad
    have hcancel : localSum G bnd v = charge v := by
      calc
        localSum G bnd v = localSum G bnd v + 0 := by simp
        _ = localSum G bnd v + (charge v + localSum G bnd v) := by
          rw [hzero]
        _ = charge v := by
          simp [add_assoc, add_left_comm, add_comm, ZModModule.add_self]
    exact hcancel
  have hdv : d v = 0 := by
    dsimp [d, adjustedCharge]
    simp [ZModModule.add_self, add_assoc, add_left_comm, add_comm]
  have hdsum : (∑ w : V, d w) = 0 := by
    dsimp [d, adjustedCharge]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_localSum_zero G bnd, hodd]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
    rw [hcharge_boundary]
    decide
  let H := G.deleteIncidenceSet v
  have hdpaths : ∀ u, d u ≠ 0 → Nonempty (H.Walk u root) := by
    intro u hu
    have huv : u ≠ v := by
      intro heq
      subst u
      exact hu hdv
    exact hconnected u root huv hroot
  let y := paritySolution H d root hdpaths
  have hy_solution : ∀ w, localSum H y w = d w :=
    paritySolution_satisfies H d root hdpaths hdsum
  have hy_zero : ∀ e ∈ incidentFinset G v, y e = 0 := by
    intro e he
    have heH : e ∉ H.edgeSet := by
      change e ∉ (G.deleteIncidenceSet v).edgeSet
      rw [SimpleGraph.edgeSet_deleteIncidenceSet]
      intro hmem
      have hev : e ∈ G.incidenceSet v := (Finset.mem_filter.mp he).2
      exact ((Set.mem_sdiff e).mp hmem).2 hev
    exact paritySolution_zero_of_not_edge d root hdpaths heH
  have hincidence (w : V) :
      incidentFinset H w = incidentFinset G w \ incidentFinset G v := by
    ext e
    simp [incidentFinset, H, SimpleGraph.edgeSet_deleteIncidenceSet,
      SimpleGraph.incidenceSet, and_assoc, and_left_comm, and_comm]
  have hlocal_y (w : V) (hw : w ≠ v) : localSum G y w = localSum H y w := by
    unfold localSum
    rw [hincidence w]
    symm
    apply Finset.sum_subset
    · intro e he
      exact (Finset.mem_sdiff.mp he).1
    · intro e heG heNot
      have heV : e ∈ incidentFinset G v := by
        by_contra hnot
        exact heNot (Finset.mem_sdiff.mpr ⟨heG, hnot⟩)
      exact hy_zero e heV
  let x : Sym2 V → F2 := fun e => bnd e + y e
  have hx_fixed : ∀ e ∈ incidentFinset G v, x e = row e := by
    intro e he
    have hev : e ∈ G.incidenceSet v := (Finset.mem_filter.mp he).2
    have hf : bnd e = row e := by simp [bnd, fixedBoundary, hev]
    change bnd e + y e = row e
    rw [hf, hy_zero e he]
    simp
  have hx_equations : ∀ w, w ≠ v → localSum G x w = charge w := by
    intro w hw
    change localSum G (fun e => bnd e + y e) w = charge w
    rw [localSum_add]
    rw [hlocal_y w hw, hy_solution w]
    have hdw : d w = charge w + localSum G bnd w := by
      dsimp [d, adjustedCharge]
      simp [bnd, hw]
    rw [hdw]
    simp [add_assoc, add_left_comm, add_comm, ZModModule.add_self]
  exact ⟨x, hx_fixed, hx_equations⟩

/-- Canonical representative of an assignment on the variables incident to a
vertex: it is zero off the local support. -/
noncomputable def localRow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (x : Sym2 V → F2) : Sym2 V → F2 :=
  fun e => if e ∈ incidentFinset G v then x e else 0

theorem signedLiteral_satisfied_iff_diff (r x : F2) :
    (if r = 0 then x = 1 else x = 0) ↔ x ≠ r := by
  by_cases hr : r = 0
  · subst r
    constructor
    · intro hx heq
      rw [heq] at hx
      exact zero_ne_one hx
    · intro hne
      rcases eq_zero_or_one x with hx | hx
      · exact False.elim (hne hx)
      · exact hx
  · have hr1 : r = 1 := eq_one_of_ne_zero r hr
    subst r
    constructor
    · intro hx heq
      rw [heq] at hx
      exact one_ne_zero hx
    · intro hne
      rcases eq_zero_or_one x with hx | hx
      · exact hx
      · exact False.elim (hne hx)

theorem blockingClauseSatisfied_iff_diff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (v : V)
    (row x : Sym2 V → F2) :
    blockingClauseSatisfied G v row x ↔
      ∃ e ∈ incidentFinset G v, x e ≠ row e := by
  classical
  constructor
  · rintro ⟨l, hl, hsat⟩
    rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
    exact ⟨e, he, (signedLiteral_satisfied_iff_diff (row e) (x e)).mp
      (by simpa [literalSatisfied] using hsat)⟩
  · rintro ⟨e, he, hdiff⟩
    refine ⟨(e, row e = 0), Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    have hsat := (signedLiteral_satisfied_iff_diff (row e) (x e)).mpr hdiff
    simpa [literalSatisfied] using hsat

/-- The standard row-blocking Tseitin CNF, as a conjunction of the clauses
excluding every local row with incorrect parity. -/
def satisfiesTseitinCNF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (x : Sym2 V → F2) : Prop :=
  ∀ v row, IsLocalRow G v row →
    localSum G row v ≠ charge v → blockingClauseSatisfied G v row x

/-- Satisfaction of the CNF after deleting exactly the clause indexed by the
local row `row₀` at vertex `v`. -/
def satisfiesTseitinCNFExcept {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (x : Sym2 V → F2)
    (v : V) (row₀ : Sym2 V → F2) : Prop :=
  ∀ w row, IsLocalRow G w row →
    localSum G row w ≠ charge w →
    (w ≠ v ∨ row ≠ row₀) →
    blockingClauseSatisfied G w row x

theorem errorClause_width_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (row : Sym2 V → F2) :
    (localErrorClause G v row).card ≤ (incidentFinset G v).card := by
  classical
  exact Finset.card_image_le

theorem errorClause_width_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (row : Sym2 V → F2)
    (hdegree : (incidentFinset G v).card ≤ 3) :
    (localErrorClause G v row).card ≤ 3 :=
  (errorClause_width_le_degree G v row).trans hdegree

theorem cubic_all_clauses_width_le_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V)
    (hdegree : ∀ v, (incidentFinset G v).card = 3) :
    ∀ v row, (localErrorClause G v row).card ≤ 3 := by
  intro v row
  exact errorClause_width_le_three G v row (by rw [hdegree v])
theorem satisfiesTseitinCNF_unsat_of_odd_charge {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (charge : V → F2)
    (hodd : (∑ v : V, charge v) = 1) :
    ¬ ∃ x, satisfiesTseitinCNF G charge x := by
  rintro ⟨x, hx⟩
  have hlocal : ∀ v, localSum G x v = charge v := by
    intro v
    let row := localRow G v x
    have hrow : IsLocalRow G v row := by
      intro e he
      simp [row, localRow, he]
    by_contra hbad
    have hmatch : ∀ e ∈ incidentFinset G v, x e = row e := by
      intro e he
      simp [row, localRow, he]
    have hsumEq := localSum_congr G x row v hmatch
    have hrowbad : localSum G row v ≠ charge v := by
      intro heq
      exact hbad (hsumEq.trans heq)
    have hclause := hx v row hrow hrowbad
    rcases (blockingClauseSatisfied_iff_diff G v row x).mp hclause with
      ⟨e, he, hne⟩
    exact hne (hmatch e he)
  have hsum := sum_localSum_zero G x
  rw [show (∑ v : V, localSum G x v) = ∑ v : V, charge v by
    apply Finset.sum_congr rfl
    intro v hv
    exact hlocal v] at hsum
  rw [hodd] at hsum
  exact one_ne_zero hsum

theorem satisfiesTseitinCNFExcept_of_fixed_local_row
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (charge : V → F2) (v : V) (row₀ x : Sym2 V → F2)
    (hrow₀ : IsLocalRow G v row₀)
    (hfixed : ∀ e ∈ incidentFinset G v, x e = row₀ e)
    (hequations : ∀ w, w ≠ v → localSum G x w = charge w) :
    satisfiesTseitinCNFExcept G charge x v row₀ := by
  intro w row hrow hwrong hnotDeleted
  by_cases hw : w = v
  · subst w
    have hrowne : row ≠ row₀ := by
      intro heq
      rcases hnotDeleted with hv | hne
      · exact hv rfl
      · exact hne heq
    have hdiff : ∃ e ∈ incidentFinset G v, row e ≠ row₀ e := by
      by_contra hnone
      have heq : row = row₀ := by
        funext e
        by_cases he : e ∈ incidentFinset G v
        · by_contra hne
          exact hnone ⟨e, he, hne⟩
        · rw [hrow e he, hrow₀ e he]
      exact hrowne heq
    obtain ⟨e, he, hne⟩ := hdiff
    exact (blockingClauseSatisfied_iff_diff G v row x).mpr
      ⟨e, he, by
        intro hxe
        exact hne (hxe.symm.trans (hfixed e he))⟩
  · have hnonzero : ∃ e ∈ incidentFinset G w, x e ≠ row e := by
      by_contra hnone
      have hmatch : ∀ e ∈ incidentFinset G w, x e = row e := by
        intro e he
        by_contra hne
        exact hnone ⟨e, he, hne⟩
      have hsumEq := localSum_congr G x row w hmatch
      exact hwrong (hsumEq.symm.trans (hequations w hw))
    exact (blockingClauseSatisfied_iff_diff G w row x).mpr hnonzero

/-- A connected graph after deleting `v` lets us fix any incorrect local row
at `v` and solve all remaining even-charge equations, making the CNF minimal. -/
theorem oddCharge_clause_deletion_satisfiable
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (charge : V → F2) (v root : V) (row : Sym2 V → F2)
    (hodd : (∑ w : V, charge w) = 1)
    (hwrong : localSum G row v ≠ charge v)
    (hroot : root ≠ v)
    (hconnected : ∀ u w, u ≠ v → w ≠ v →
      Nonempty ((G.deleteIncidenceSet v).Walk u w))
    (hdegree : ∀ w, (incidentFinset G w).card = 3)
    (hlocal : IsLocalRow G v row) :
    ∃ x, satisfiesTseitinCNFExcept G charge x v row ∧
      (localErrorClause G v row).card ≤ 3 := by
  obtain ⟨x, hfix, heqs⟩ :=
    vertex_deleted_even_system_solution G charge v root row hodd hwrong
      hroot hconnected
  have hdegree_v : (incidentFinset G v).card ≤ 3 := by
    have h := hdegree v
    omega
  exact ⟨x, satisfiesTseitinCNFExcept_of_fixed_local_row
    G charge v row x hlocal hfix heqs,
    errorClause_width_le_three G v row hdegree_v⟩


end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph
noncomputable section

theorem indexedSatisfies_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (x : Sym2 V → F2) :
    indexedSatisfies G charge x ↔ satisfiesTseitinCNF G charge x := by
  constructor
  · intro h v row hr hbad
    exact h ⟨⟨v, row⟩, hr, hbad⟩
  · intro h c
    exact h c.1.1 c.1.2 c.2.1 c.2.2

theorem indexedFormula_unsatisfiable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (hodd : (∑ v : V, charge v) = 1) :
    ¬ ∃ x, indexedSatisfies G charge x := by
  rintro ⟨x, hx⟩
  exact satisfiesTseitinCNF_unsat_of_odd_charge G charge hodd
    ⟨x, (indexedSatisfies_iff G charge x).mp hx⟩

theorem indexedFormula_delete_clause_satisfiable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) (c : ClauseIndex G charge) (root : V)
    (hodd : (∑ v : V, charge v) = 1) (hroot : root ≠ c.1.1)
    (hconnected : ∀ u w, u ≠ c.1.1 → w ≠ c.1.1 →
      Nonempty ((G.deleteIncidenceSet c.1.1).Walk u w))
    (hdegree : ∀ v, (incidentFinset G v).card = 3) :
    ∃ x, (∀ d : ClauseIndex G charge, d ≠ c →
      blockingClauseSatisfied G d.1.1 d.1.2 x) ∧ (indexedClause G charge c).card ≤ 3 := by
  obtain ⟨x, hx, hwidth⟩ := oddCharge_clause_deletion_satisfiable
    G charge c.1.1 root c.1.2 hodd c.2.2 hroot hconnected hdegree c.2.1
  refine ⟨x, ?_, hwidth⟩
  intro d hne
  apply hx d.1.1 d.1.2 d.2.1 d.2.2
  by_contra h
  push Not at h
  apply hne
  apply Subtype.ext
  exact Prod.ext h.1 h.2

end
end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev FormulaVertex (G : SimpleGraph V) (charge : V → F2) :=
  ClauseIndex G charge ⊕ Sym2 V

def incidenceAdj (G : SimpleGraph V) (charge : V → F2) :
    FormulaVertex G charge → FormulaVertex G charge → Prop
  | .inl c, .inr e => ∃ b, (e,b) ∈ indexedClause G charge c
  | .inr e, .inl c => ∃ b, (e,b) ∈ indexedClause G charge c
  | _, _ => False

def incidenceGraph (G : SimpleGraph V) (charge : V → F2) :
    SimpleGraph (FormulaVertex G charge) where
  Adj := incidenceAdj G charge
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> exact h
  loopless := by
    constructor
    intro x
    cases x <;> simp [incidenceAdj]

/-- Every non-isolated vertex has an incorrect local row; it is either the
zero row or the indicator of one incident edge. -/
theorem exists_indexedClause_at (G : SimpleGraph V) (charge : V → F2) (v : V)
    (hdegree : 0 < (incidentFinset G v).card) :
    ∃ c : ClauseIndex G charge, c.1.1 = v := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hdegree
  by_cases hc : charge v = 0
  · let row : Sym2 V → F2 := fun f => if f = e then 1 else 0
    have hlocal : IsLocalRow G v row := by
      intro f hf
      have hne : f ≠ e := by intro h; exact hf (h ▸ he)
      simp [row, hne]
    have hsum : localSum G row v = 1 := by
      simpa [row, he] using localSum_edgeIndicator G e v
    have hbad : localSum G row v ≠ charge v := by simp [hsum, hc]
    exact ⟨⟨⟨v, row⟩, hlocal, hbad⟩, rfl⟩
  · let row : Sym2 V → F2 := fun _ => 0
    have hlocal : IsLocalRow G v row := by intro e he; rfl
    have hsum : localSum G row v = 0 := by simp [localSum, row]
    have hbad : localSum G row v ≠ charge v := by simpa [hsum] using Ne.symm hc
    exact ⟨⟨⟨v, row⟩, hlocal, hbad⟩, rfl⟩

def chosenClause (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) (v : V) : ClauseIndex G charge :=
  Classical.choose (exists_indexedClause_at G charge v (hdegree v))

theorem chosenClause_vertex (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) (v : V) :
    (chosenClause G charge hdegree v).1.1 = v :=
  Classical.choose_spec (exists_indexedClause_at G charge v (hdegree v))

def incidenceVertex (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) : V → FormulaVertex G charge :=
  fun v => Sum.inl (chosenClause G charge hdegree v)

def incidenceEdge (G : SimpleGraph V) (charge : V → F2) : Sym2 V → FormulaVertex G charge :=
  Sum.inr

theorem incidenceVertex_injective (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) :
    Function.Injective (incidenceVertex G charge hdegree) := by
  intro u v h
  have hc : chosenClause G charge hdegree u = chosenClause G charge hdegree v :=
    Sum.inl.inj h
  have := congrArg (fun c : ClauseIndex G charge => c.1.1) hc
  simpa [chosenClause_vertex] using this

theorem incidenceEdge_injective (G : SimpleGraph V) (charge : V → F2) :
    Function.Injective (incidenceEdge G charge) := Sum.inr_injective

theorem incidence_images_disjoint (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) (v : V) (e : Sym2 V) :
    incidenceVertex G charge hdegree v ≠ incidenceEdge G charge e := by
  intro h
  cases h

theorem incidenceVertex_edge_adj (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) {u v : V} (h : G.Adj u v) :
    (incidenceGraph G charge).Adj (incidenceVertex G charge hdegree u)
      (incidenceEdge G charge s(u,v)) ∧
    (incidenceGraph G charge).Adj (incidenceVertex G charge hdegree v)
      (incidenceEdge G charge s(u,v)) := by
  have hedge (x : V) (he : s(u,v) ∈ incidentFinset G x) :
      (incidenceGraph G charge).Adj (incidenceVertex G charge hdegree x)
        (incidenceEdge G charge s(u,v)) := by
    let c := chosenClause G charge hdegree x
    change ∃ b, (s(u,v), b) ∈ localErrorClause G c.1.1 c.1.2
    have hc := chosenClause_vertex G charge hdegree x
    rw [hc]
    exact ⟨decide (c.1.2 s(u,v) = 0), Finset.mem_image.mpr ⟨s(u,v), he, rfl⟩⟩
  constructor
  · apply hedge
    simp [incidentFinset, G.mk'_mem_incidenceSet_iff, h]
  · apply hedge
    simp [incidentFinset, G.mk'_mem_incidenceSet_iff, h]

end
end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph

/-- Every cross-band bramble of a non-isolated graph lifts to the incidence
graph of its actual Tseitin clauses, by selecting one real clause at each
vertex and retaining the intervening edge variables. -/
noncomputable def incidenceCrossBands {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card)
    {n : ℕ} (C : P06GridBramble.CrossBands G n) :
    P06GridBramble.CrossBands (incidenceGraph G charge) n := by
  classical
  refine C.subdivide (incidenceVertex G charge hdegree) (incidenceEdge G charge)
    (incidenceVertex_injective G charge hdegree) (incidenceEdge_injective G charge)
    (incidence_images_disjoint G charge hdegree) ?_
  intro u v h
  obtain ⟨h₁, h₂⟩ := incidenceVertex_edge_adj G charge hdegree h
  exact ⟨h₁, h₂.symm⟩

end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph P06OrTseitinGraph
noncomputable section

variable {V Gate : Type} [Fintype V] [DecidableEq V]
  [Fintype Gate] [DecidableEq Gate]

local instance bridgeProofDecEq (G : SimpleGraph V) (charge : V → F2) :
    DecidableEq (ClauseIndex G charge) := Classical.decEq _

theorem RawOrCircuit.support_eq (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3) (R : RawOrCircuit (Gate := Gate) G charge)
    (c : ClauseIndex G charge) :
    clauseSupport (R.toCircuit G charge hdegree) c = indexedClause G charge c := by
  ext l
  simp only [clauseSupport, P06OrTseitinGraph.support, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact R.support_exact c l

theorem RawOrCircuit.sourceAdj_eq_incidence (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3) (R : RawOrCircuit (Gate := Gate) G charge) :
    SourceAdj (R.toCircuit G charge hdegree) = (incidenceGraph G charge).Adj := by
  funext a b
  apply propext
  cases a with
  | inl c =>
    cases b with
    | inl d => rfl
    | inr e =>
      change (∃ l, l ∈ clauseSupport (R.toCircuit G charge hdegree) c ∧ l.1 = e) ↔
        (∃ s, (e,s) ∈ indexedClause G charge c)
      rw [R.support_eq G charge hdegree c]
      constructor
      · rintro ⟨⟨f,s⟩, hl, hf⟩
        change f = e at hf
        subst f
        exact ⟨s, hl⟩
      · rintro ⟨s, hs⟩
        exact ⟨(e,s), hs, rfl⟩
  | inr e =>
    cases b with
    | inr f => rfl
    | inl c =>
      change (∃ l, l ∈ clauseSupport (R.toCircuit G charge hdegree) c ∧ l.1 = e) ↔
        (∃ s, (e,s) ∈ indexedClause G charge c)
      rw [R.support_eq G charge hdegree c]
      constructor
      · rintro ⟨⟨f,s⟩, hl, hf⟩
        change f = e at hf
        subst f
        exact ⟨s, hl⟩
      · rintro ⟨s, hs⟩
        exact ⟨(e,s), hs, rfl⟩

/-- Every tree decomposition of every such shared OR encoding has a bag
at least as large as the original graph's number of cross bands. -/
theorem shared_or_bag_lower_bound (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3)
    (R : RawOrCircuit (Gate := Gate) G charge) {n : ℕ}
    (bands : P06GridBramble.CrossBands G n) {T : Type} [Fintype T]
    (D : FiniteTreeDecomposition
      (Vertex Gate (Sym2 V × Bool) (Sym2 V) (ClauseIndex G charge)) T
      (Adj (R.toCircuit G charge hdegree))) :
    ∃ t, n ≤ (D.bag t).card := by
  classical
  let C := R.toCircuit G charge hdegree
  have hpositive : ∀ v, 0 < (incidentFinset G v).card := by
    intro v
    rw [hdegree v]
    decide
  let pulled := pullbackDecomposition C D
  let sourceD : FiniteTreeDecomposition (FormulaVertex G charge) T
      (incidenceGraph G charge).Adj := {
    tree := pulled.tree
    bag := pulled.bag
    vertex_covered := pulled.vertex_covered
    edge_covered := by
      intro u v h
      apply pulled.edge_covered
      rw [R.sourceAdj_eq_incidence G charge hdegree]
      exact h
    running_intersection := pulled.running_intersection
  }
  obtain ⟨t, ht⟩ := crossBands_bag_lower_bound
    (incidenceCrossBands G charge hpositive bands) sourceD
  refine ⟨t, ht.trans ?_⟩
  exact pullbackBag_card_le C D t

/-- The numerical treewidth of every such encoding is at least n - 1. -/
theorem shared_or_treewidth_lower_bound (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3)
    (R : RawOrCircuit (Gate := Gate) G charge) {n : ℕ}
    (bands : P06GridBramble.CrossBands G n) :
    n ≤ treewidth (Adj (R.toCircuit G charge hdegree)) + 1 := by
  classical
  obtain ⟨D, hD⟩ := treewidth_mem_decompositionWidths (Adj (R.toCircuit G charge hdegree))
  let := D.indexFintype
  obtain ⟨t, ht⟩ := shared_or_bag_lower_bound G charge hdegree R bands D.decomposition
  have hcap : (D.decomposition.bag t).card ≤ bagCapacity D.decomposition :=
    Finset.le_sup (f := fun s => (D.decomposition.bag s).card) (Finset.mem_univ t)
  have hw : D.width = bagCapacity D.decomposition - 1 := rfl
  omega

/-- The same lower bound for the emitted incidence graph itself, excluding
short-clause vertices for inputs that the OR gate does not have. -/
theorem shared_or_actual_bag_lower_bound (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3)
    (R : RawOrCircuit (Gate := Gate) G charge) {n : ℕ}
    (bands : P06GridBramble.CrossBands G n) {T : Type} [Fintype T]
    (D : FiniteTreeDecomposition
      (ActualVertex (R.toCircuit G charge hdegree)) T
      (actualAdj (R.toCircuit G charge hdegree))) :
    ∃ t, n ≤ (D.bag t).card := by
  classical
  let C := R.toCircuit G charge hdegree
  have hpositive : ∀ v, 0 < (incidentFinset G v).card := by
    intro v
    rw [hdegree v]
    decide
  let pulled := actualPullbackDecomposition C D
  let sourceD : FiniteTreeDecomposition (FormulaVertex G charge) T
      (incidenceGraph G charge).Adj := {
    tree := pulled.tree
    bag := pulled.bag
    vertex_covered := pulled.vertex_covered
    edge_covered := by
      intro u v h
      apply pulled.edge_covered
      rw [R.sourceAdj_eq_incidence G charge hdegree]
      exact h
    running_intersection := pulled.running_intersection
  }
  obtain ⟨t, ht⟩ := crossBands_bag_lower_bound
    (incidenceCrossBands G charge hpositive bands) sourceD
  exact ⟨t, ht.trans (actualPullbackBag_card_le C D t)⟩

theorem shared_or_actual_treewidth_lower_bound (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, (incidentFinset G v).card = 3)
    (R : RawOrCircuit (Gate := Gate) G charge) {n : ℕ}
    (bands : P06GridBramble.CrossBands G n) :
    n ≤ treewidth (actualAdj (R.toCircuit G charge hdegree)) + 1 := by
  classical
  obtain ⟨D, hD⟩ := treewidth_mem_decompositionWidths
    (actualAdj (R.toCircuit G charge hdegree))
  let := D.indexFintype
  obtain ⟨t, ht⟩ := shared_or_actual_bag_lower_bound G charge hdegree R bands D.decomposition
  have hcap : (D.decomposition.bag t).card ≤ bagCapacity D.decomposition :=
    Finset.le_sup (f := fun s => (D.decomposition.bag s).card) (Finset.mem_univ t)
  have hw : D.width = bagCapacity D.decomposition - 1 := rfl
  omega

end
end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph P06OrTseitinGraph
open CycleGridFamily
open scoped Classical
noncomputable section

local instance cycleProofDecEq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) :
    DecidableEq (ClauseIndex G charge) := Classical.decEq _

theorem gridCharge_sum {n : ℕ} (hn : 3 ≤ n) :
    (∑ v, gridCharge hn v) = 1 := by
  classical
  simp [gridCharge]

theorem WalkAvoid.deleted_walk {V : Type} {G : SimpleGraph V} {d a b : V}
    (p : CycleGridFamily.WalkAvoid G d a b) : Nonempty ((G.deleteIncidenceSet d).Walk a b) := by
  induction p with
  | refl ha => exact ⟨.nil⟩
  | step ha hab hb htail ih =>
    exact ⟨.cons (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
      (Classical.choice ih)⟩

theorem grid_delete_clause_satisfiable {n : ℕ} (hn : 3 ≤ n)
    (c : ClauseIndex (graph n) (gridCharge hn)) :
    ∃ x, (∀ d : ClauseIndex (graph n) (gridCharge hn), d ≠ c →
      blockingClauseSatisfied (graph n) d.1.1 d.1.2 x) ∧
      (indexedClause (graph n) (gridCharge hn) c).card ≤ 3 := by
  let root : CycleGridFamily.Vertex n := (!c.1.1.1, c.1.1.2)
  have hroot : root ≠ c.1.1 := by
    intro h
    have hs := congrArg Prod.fst h
    cases hb : c.1.1.1 <;> simp [root, hb] at hs
  apply indexedFormula_delete_clause_satisfiable (graph n) (gridCharge hn) c root
    (gridCharge_sum hn) hroot
  · intro u v hu hv
    exact WalkAvoid.deleted_walk (deletion_connected hn c.1.1 u v hu hv)
  · exact grid_cubic hn

/-- The explicit cubic family is minimally unsatisfiable 3-CNF. Every finite
acyclic shared-OR realization has Tseitin incidence treewidth at least n−1. -/
theorem cycleGrid_minimal_unsat_and_or_width {Gate : Type} [Fintype Gate] [DecidableEq Gate]
    {n : ℕ} (hn : 3 ≤ n) :
    (¬ ∃ x, indexedSatisfies (graph n) (gridCharge hn) x) ∧
    (∀ c, ∃ x, (∀ d : ClauseIndex (graph n) (gridCharge hn), d ≠ c →
      blockingClauseSatisfied (graph n) d.1.1 d.1.2 x) ∧
      (indexedClause (graph n) (gridCharge hn) c).card ≤ 3) ∧
    (∀ R : RawOrCircuit (Gate := Gate) (graph n) (gridCharge hn),
      n ≤ treewidth (actualAdj (R.toCircuit (graph n) (gridCharge hn) (grid_cubic hn))) + 1) := by
  refine ⟨indexedFormula_unsatisfiable (graph n) (gridCharge hn) (gridCharge_sum hn),
    grid_delete_clause_satisfiable hn, ?_⟩
  intro R
  convert shared_or_actual_treewidth_lower_bound (graph n) (gridCharge hn) (grid_cubic hn) R
    (CycleGridFamily.crossBands hn) using 1
  congr 2

end
end P06TseitinDeletion

namespace P06TseitinDeletion
open SimpleGraph P06OrTseitinGraph CycleGridFamily
open scoped Classical
noncomputable section

local instance canonicalProofDecEq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2) :
    DecidableEq (ClauseIndex G charge) := Classical.decEq _

/-- The direct one-gate-per-clause realization shows that the class of
shared-OR circuits quantified in the lower bound is not empty. -/
def directOrCircuit {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (charge : V → F2)
    (hdegree : ∀ v, 0 < (incidentFinset G v).card) :
    RawOrCircuit (Gate := ULift (ClauseIndex G charge)) G charge where
  inputs := fun c => (indexedClause G charge c.down).image Sum.inl
  root := ULift.up
  rank := fun _ => 0
  input_nonempty := by
    intro c
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hdegree c.down.1.1)
    let l := (e, decide (c.down.1.2 e = 0))
    have hl : l ∈ indexedClause G charge c.down := by
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    exact ⟨Sum.inl l, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
  rank_decreases := by
    intro g h hin
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hin
    cases heq
  support_exact := by
    intro c l
    constructor
    · intro h
      cases h with
      | literal hm =>
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
        have : k = l := Sum.inl.inj heq
        simpa [this] using hk
      | gate hm _ =>
        obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
        cases heq
    · intro hl
      exact Derives.literal (Finset.mem_image.mpr ⟨l, hl, rfl⟩)

/-- Complete explicit family: nonempty OR-circuit class, minimally
unsatisfiable 3-CNF, and unbounded treewidth for every OR-only sharing. -/
theorem cycleGrid_complete_family {n : ℕ} (hn : 3 ≤ n) :
    Nonempty (RawOrCircuit (Gate := ULift (ClauseIndex (graph n) (gridCharge hn)))
        (graph n) (gridCharge hn)) ∧
    (¬ ∃ x, indexedSatisfies (graph n) (gridCharge hn) x) ∧
    (∀ c, ∃ x, (∀ d : ClauseIndex (graph n) (gridCharge hn), d ≠ c →
      blockingClauseSatisfied (graph n) d.1.1 d.1.2 x) ∧
      (indexedClause (graph n) (gridCharge hn) c).card ≤ 3) ∧
    (∀ (Gate : Type) [Fintype Gate] [DecidableEq Gate]
      (R : RawOrCircuit (Gate := Gate) (graph n) (gridCharge hn)),
      n ≤ treewidth (actualAdj (R.toCircuit (graph n) (gridCharge hn) (grid_cubic hn))) + 1) := by
  have hpositive : ∀ v, 0 < (incidentFinset (graph n) v).card := by
    intro v
    rw [grid_cubic hn v]
    decide
  refine ⟨⟨directOrCircuit (graph n) (gridCharge hn) hpositive⟩, ?_⟩
  refine ⟨indexedFormula_unsatisfiable (graph n) (gridCharge hn) (gridCharge_sum hn),
    grid_delete_clause_satisfiable hn, ?_⟩
  intro Gate _ _ R
  exact (cycleGrid_minimal_unsat_and_or_width (Gate := Gate) hn).2.2 R

end
end P06TseitinDeletion

theorem solution : P06TseitinDeletion.CycleGridCompleteFamily := by
  intro n hn
  exact P06TseitinDeletion.cycleGrid_complete_family hn

#print axioms P06TseitinDeletion.cycleGrid_complete_family
#print axioms solution
