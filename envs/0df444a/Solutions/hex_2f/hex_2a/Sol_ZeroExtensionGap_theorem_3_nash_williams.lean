-- Prove2me | solution 1 for ZeroExtensionGap.theorem_3_nash_williams
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:13:11.165012+00:00
-- url     : https://prove2.me/submissions/3b11dc70-02fd-4637-b176-f053230ddb45

import Mathlib
import Definitions.hex_e0.hex_0a.Def_ZeroExtensionGap_MGraph

/-!
Nash-Williams' forest-partition theorem for finite loopless multigraphs.
Sufficiency is proved by the classical exchange argument (cf. Diestel, Thm 2.4.4):
take a maximum partial colouring into forests; if an edge `e₀` is uncovered, look at the set
`E₀` of edges that are uncovered in some colouring reachable from it by single swaps, and at the
vertex set `U` of the `E₀`-component of `e₀`. Every colour class restricted to `E₀` connects `U`,
so `G[U]` has at least `a(|U|-1)+1` edges, a contradiction.
-/

namespace Sol_ZEG_NW
open Classical
open ZeroExtensionGap

variable {V E : Type*} (ends : E → Sym2 V)

/-- `x` and `y` are joined by an edge of `s`. -/
def EAdj (s : Set E) (x y : V) : Prop := ∃ e ∈ s, ends e = s(x, y)

/-- Connectivity using the edges of `s`. -/
def Conn (s : Set E) : V → V → Prop := Relation.ReflTransGen (EAdj ends s)

/-- Forest: every edge is a bridge. -/
def Fr (s : Set E) : Prop := ∀ e ∈ s, ∀ x y, ends e = s(x, y) → ¬ Conn ends (s \ {e}) x y

variable {ends}

lemma sym2_exists (z : Sym2 V) : ∃ x y, z = s(x, y) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) z

lemma EAdj.symm {s : Set E} {x y : V} (h : EAdj ends s x y) : EAdj ends s y x := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, h.trans Sym2.eq_swap⟩

lemma Conn.refl' (s : Set E) (x : V) : Conn ends s x x := Relation.ReflTransGen.refl

lemma Conn.trans {s : Set E} {x y z : V} (h1 : Conn ends s x y) (h2 : Conn ends s y z) :
    Conn ends s x z := Relation.ReflTransGen.trans h1 h2

lemma Conn.symm {s : Set E} {x y : V} (h : Conn ends s x y) : Conn ends s y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact Relation.ReflTransGen.head (EAdj.symm h') ih

lemma Conn.of_edge {s : Set E} {e : E} (he : e ∈ s) {x y : V} (h : ends e = s(x, y)) :
    Conn ends s x y := Relation.ReflTransGen.single ⟨e, he, h⟩

lemma Conn.mono {s t : Set E} (hst : s ⊆ t) {x y : V} (h : Conn ends s x y) :
    Conn ends t x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih =>
    obtain ⟨e, he, h'⟩ := h'
    exact Relation.ReflTransGen.tail ih ⟨e, hst he, h'⟩

lemma Conn.tail' {s : Set E} {x y z : V} (h : Conn ends s x y) (h' : EAdj ends s y z) :
    Conn ends s x z := Relation.ReflTransGen.tail h h'

lemma Conn.of_sym2 {s : Set E} {x y p q : V} (h : s(p, q) = s(x, y)) (hc : Conn ends s p q) :
    Conn ends s x y := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact hc
  · subst h1; subst h2; exact hc.symm

lemma conn_insert {T : Set E} {f : E} {u v : V} (h : Conn ends (insert f T) u v) :
    Conn ends T u v ∨ ∃ p q, ends f = s(p, q) ∧ Conn ends T u p ∧ Conn ends T q v := by
  induction h with
  | refl => exact Or.inl (Conn.refl' _ _)
  | @tail w v' _ hst ih =>
    obtain ⟨e, he, hew⟩ := hst
    rcases he with rfl | he
    · rcases ih with ih | ⟨p, q, hpq, hup, hqw⟩
      · exact Or.inr ⟨w, v', hew, ih, Conn.refl' _ _⟩
      · rw [hpq] at hew
        rcases Sym2.eq_iff.1 hew with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact Or.inl (hup.trans hqw.symm)
        · subst h1; subst h2; exact Or.inl hup
    · rcases ih with ih | ⟨p, q, hpq, hup, hqw⟩
      · exact Or.inl (ih.tail' ⟨e, he, hew⟩)
      · exact Or.inr ⟨p, q, hpq, hup, hqw.tail' ⟨e, he, hew⟩⟩

lemma conn_insert_of_conn {S T : Set E} (hTS : T ⊆ S) {f : E} {x y : V} (hf : ends f = s(x, y))
    (hxy : Conn ends S x y) {u v : V} (h : Conn ends (insert f T) u v) : Conn ends S u v := by
  rcases conn_insert h with h | ⟨p, q, hpq, hup, hqv⟩
  · exact h.mono hTS
  · have : Conn ends S p q := Conn.of_sym2 (hf.symm.trans hpq) hxy
    exact ((hup.mono hTS).trans this).trans (hqv.mono hTS)

lemma conn_restrict {s : Set E} {x v : V} (h : Conn ends s x v) :
    Conn ends {e | e ∈ s ∧ ∀ z ∈ ends e, Conn ends s x z} x v := by
  induction h with
  | refl => exact Conn.refl' _ _
  | tail hxw hst ih =>
    obtain ⟨e, he, hew⟩ := hst
    refine ih.tail' ⟨e, ⟨he, ?_⟩, hew⟩
    intro z hz
    rw [hew, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hxw
    · exact Relation.ReflTransGen.tail hxw ⟨e, he, hew⟩

lemma Fr.mono {s t : Set E} (hts : t ⊆ s) (h : Fr ends s) : Fr ends t := fun e he x y hxy hc =>
  h e (hts he) x y hxy (hc.mono (Set.sdiff_subset_sdiff_left hts))

lemma Fr.insert_edge {s : Set E} (h : Fr ends s) {f : E} (hf : f ∉ s) {x y : V}
    (hfxy : ends f = s(x, y)) (hn : ¬ Conn ends s x y) : Fr ends (insert f s) := by
  intro e he u v huv hc
  by_cases hef : e = f
  · subst hef
    have : insert e s \ {e} = s := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro hz; exact ⟨Or.inr hz, fun h' => hf (h' ▸ hz)⟩
    rw [this] at hc
    exact hn (Conn.of_sym2 (huv.symm.trans hfxy) hc)
  · have hes : e ∈ s := by
      rcases he with h' | h'
      · exact absurd h' hef
      · exact h'
    have : insert f s \ {e} = insert f (s \ {e}) := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · subst h1; exact ⟨Or.inl rfl, fun h' => hef h'.symm⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this] at hc
    rcases conn_insert hc with hc | ⟨p, q, hpq, hup, hqv⟩
    · exact h e hes u v huv hc
    · have hs : s \ {e} ⊆ s := Set.sdiff_subset
      have : Conn ends s p q :=
        ((hup.mono hs).symm.trans (Conn.of_edge hes huv)).trans (hqv.mono hs).symm
      exact hn (Conn.of_sym2 (hpq.symm.trans hfxy) this)

lemma Fr.bridge_conn (x y : V) : ∀ (s : Finset E), Fr ends (s : Set E) →
    Conn ends (s : Set E) x y →
    Conn ends {g | g ∈ (s : Set E) ∧ ¬ Conn ends ((s : Set E) \ {g}) x y} x y := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hs hc
  by_cases hall : ∀ g ∈ s, ¬ Conn ends ((s : Set E) \ {g}) x y
  · refine hc.mono ?_
    intro g hg
    exact ⟨hg, hall g hg⟩
  · push Not at hall
    obtain ⟨g, hg, hgc⟩ := hall
    have hsub : s.erase g ⊂ s := Finset.erase_ssubset hg
    have hcoe : ((s.erase g : Finset E) : Set E) = (s : Set E) \ {g} := by
      simp [Finset.coe_erase]
    have := ih _ hsub (hs.mono (by rw [hcoe]; exact Set.sdiff_subset)) (by rw [hcoe]; exact hgc)
    refine this.mono ?_
    rintro k ⟨hk, hnc⟩
    rw [hcoe] at hk hnc
    refine ⟨hk.1, fun hc' => ?_⟩
    have hkg : k ≠ g := hk.2
    obtain ⟨p, q, hpq⟩ := sym2_exists (ends g)
    have hgs : g ∈ (s : Set E) := hg
    apply hs g hgs p q hpq
    obtain ⟨T, hT⟩ : ∃ T : Set E, T = ((s : Set E) \ {g}) \ {k} := ⟨_, rfl⟩
    rw [← hT] at hnc
    have e1 : (s : Set E) \ {k} = insert g T := by
      ext z; simp only [hT, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hzg : z = g
        · exact Or.inl hzg
        · exact Or.inr ⟨⟨h1, hzg⟩, h2⟩
      · rintro (h1 | ⟨⟨h1, _⟩, h3⟩)
        · subst h1; exact ⟨hgs, fun h' => hkg h'.symm⟩
        · exact ⟨h1, h3⟩
    have e2 : (s : Set E) \ {g} = insert k T := by
      ext z; simp only [hT, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hzk : z = k
        · exact Or.inl hzk
        · exact Or.inr ⟨⟨h1, h2⟩, hzk⟩
      · rintro (h1 | ⟨⟨h1, h2⟩, _⟩)
        · subst h1; exact ⟨hk.1, hkg⟩
        · exact ⟨h1, h2⟩
    rw [e1] at hc'
    rw [e2] at hgc ⊢
    rcases conn_insert hc' with hc' | ⟨p1, q1, h1, hx1, hy1⟩
    · exact absurd hc' hnc
    rcases conn_insert hgc with hc'' | ⟨p2, q2, h2, hx2, hy2⟩
    · exact absurd hc'' hnc
    have hTi : T ⊆ insert k T := Set.subset_insert _ _
    have : Conn ends (insert k T) p1 q1 :=
      (((hx1.symm.trans hx2).mono hTi).trans (Conn.of_edge (Set.mem_insert _ _) h2)).trans
        ((hy2.trans hy1.symm).mono hTi)
    exact Conn.of_sym2 (h1.symm.trans hpq) this

lemma Fr.isForest {s : Set E} (hloop : ∀ e, ¬ (ends e).IsDiag) (h : Fr ends s) :
    MIsForest ends s := by
  refine ⟨fun e _ => hloop e, ?_, ?_⟩
  · intro e he e' he' hee
    by_contra hne
    obtain ⟨x, y, hxy⟩ := sym2_exists (ends e)
    exact h e he x y hxy (Conn.of_edge (show e' ∈ s \ {e} from ⟨he', fun h' => hne h'.symm⟩)
      (hee.symm.trans hxy))
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro v w hvw
    rw [SimpleGraph.isBridge_iff]
    intro hr
    rw [SimpleGraph.fromEdgeSet_adj] at hvw
    obtain ⟨⟨e, he, hew⟩, hne⟩ := hvw
    apply h e he v w hew
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    revert hr
    generalize hG' : (SimpleGraph.fromEdgeSet (ends '' s)).deleteEdges {s(v, w)} = G'
    suffices key : ∀ z, Relation.ReflTransGen G'.Adj v z → Conn ends (s \ {e}) v z from key w
    intro z hr
    subst hG'
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj] at hpq
      obtain ⟨⟨⟨e', he', he'pq⟩, _⟩, hne'⟩ := hpq
      refine Relation.ReflTransGen.tail ih ⟨e', ⟨he', ?_⟩, he'pq⟩
      intro hee
      have hee' : e' = e := hee
      subst hee'
      exact hne' (he'pq.symm.trans hew)

lemma card_le_of_conn (K : Finset E) (U : Finset V) (x0 : V) (hx0 : x0 ∈ U)
    (hends : ∀ e ∈ K, ∀ z ∈ ends e, z ∈ U) (hconn : ∀ v ∈ U, Conn ends (K : Set E) x0 v) :
    U.card ≤ K.card + 1 := by
  let G : SimpleGraph (U : Set V) :=
    (SimpleGraph.fromEdgeSet (ends '' (K : Set E))).induce (U : Set V)
  have hreach : ∀ v, Conn ends (K : Set E) x0 v → ∀ hv : v ∈ U,
      G.Reachable ⟨x0, hx0⟩ ⟨v, hv⟩ := by
    intro v hc
    induction hc with
    | refl => intro _; rfl
    | @tail w v _ hst ih =>
      obtain ⟨e, he, hew⟩ := hst
      intro hv
      have hw : w ∈ U := hends e he w (by rw [hew]; exact Sym2.mem_mk_left _ _)
      refine (ih hw).trans ?_
      by_cases hwv : w = v
      · subst hwv; rfl
      · apply SimpleGraph.Adj.reachable
        show (SimpleGraph.fromEdgeSet _).Adj w v
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨e, he, hew⟩, hwv⟩
  have hG : G.Connected := by
    have : Nonempty (U : Set V) := ⟨⟨x0, hx0⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact (hreach p (hconn p hp) hp).symm.trans (hreach q (hconn q hq) hq)
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ K.card := by
    rw [Nat.card_coe_set_eq]
    calc G.edgeSet.ncard ≤ (ends '' (K : Set E)).ncard := by
          apply Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val)
          · intro z hz
            induction z using Sym2.ind with
            | h p q =>
              have : (SimpleGraph.fromEdgeSet (ends '' (K : Set E))).Adj p.1 q.1 := hz
              rw [SimpleGraph.fromEdgeSet_adj] at this
              simpa [Sym2.map_mk] using this.1
          · exact (Sym2.map.injective Subtype.val_injective).injOn
      _ ≤ (K : Set E).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = K.card := Set.ncard_coe_finset K
  have h3 : Nat.card (U : Set V) = U.card := by simp
  omega

lemma card_le_of_forest [Fintype V] {s : Set E} (hs : MIsForest ends s) (K : Finset E)
    (hK : (K : Set E) ⊆ s) (S : Finset V) (hS : S.Nonempty)
    (hends : ∀ e ∈ K, ∀ z ∈ ends e, z ∈ S) : K.card + 1 ≤ S.card := by
  let H := SimpleGraph.fromEdgeSet (ends '' (K : Set E))
  have hHa : H.IsAcyclic := hs.2.2.anti (SimpleGraph.fromEdgeSet_mono (Set.image_mono hK))
  let G := H.induce (S : Set V)
  have hGa : G.IsAcyclic := hHa.induce _
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨T, hGT, -, hT⟩ := (SimpleGraph.connected_top (V := (S : Set V))).exists_isTree_le_of_le_of_isAcyclic
    le_top hGa
  have hTc := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
  have hGT' : Nat.card G.edgeSet ≤ Nat.card T.edgeSet := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hGT)
  have hsupp : H.support ⊆ (S : Set V) := by
    intro v hv
    rw [SimpleGraph.mem_support] at hv
    obtain ⟨w, hw⟩ := hv
    rw [SimpleGraph.fromEdgeSet_adj] at hw
    obtain ⟨⟨e, he, hew⟩, _⟩ := hw
    exact hends e he v (by rw [hew]; exact Sym2.mem_mk_left _ _)
  have hGH : Nat.card G.edgeSet = Nat.card H.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← SimpleGraph.edgeFinset_card]
    convert SimpleGraph.card_edgeFinset_induce_of_support_subset hsupp
  have hHK : Nat.card H.edgeSet = K.card := by
    rw [Nat.card_coe_set_eq, SimpleGraph.edgeSet_fromEdgeSet]
    have : ends '' (K : Set E) \ Sym2.diagSet = ends '' (K : Set E) := by
      apply sdiff_eq_left.2
      rw [Set.disjoint_left]
      rintro _ ⟨e, _, rfl⟩ hd
      exact hs.1 e (hK ‹_›) hd
    rw [this, (hs.2.1.mono hK).ncard_image, Set.ncard_coe_finset]
  have h3 : Nat.card (S : Set V) = S.card := by simp
  omega

/-! ### Partial colourings and swaps -/

section Colouring
variable {a : ℕ}

/-- Colour class `i` of a partial colouring. -/
def cls (c : E → Option (Fin a)) (i : Fin a) : Set E := {e | c e = some i}

variable (ends) in
def Valid (c : E → Option (Fin a)) : Prop := ∀ i, Fr ends (cls c i)

noncomputable def cov [Fintype E] (c : E → Option (Fin a)) : ℕ :=
  (Finset.univ.filter fun e => c e ≠ none).card

variable (ends) in
/-- Single swap: colour the uncovered edge `f` with `i`, uncolour `g` (of colour `i`). -/
def Step (c c' : E → Option (Fin a)) : Prop :=
  ∃ f g i, c f = none ∧ c g = some i ∧
    (∀ x y, ends f = s(x, y) → ¬ Conn ends (cls c i \ {g}) x y) ∧
    c' = Function.update (Function.update c g none) f (some i)

lemma cls_add {c : E → Option (Fin a)} {f : E} {i j : Fin a} :
    cls (Function.update c f (some i)) j ⊆ insert f (cls c j) := by
  intro e he
  by_cases hef : e = f
  · exact Or.inl hef
  · right; simpa [cls, Function.update_apply, hef] using he

lemma cls_add_self {c : E → Option (Fin a)} {f : E} {i : Fin a} :
    cls (Function.update c f (some i)) i = insert f (cls c i) := by
  ext e
  by_cases hef : e = f
  · subst hef; simp [cls]
  · simp [cls, Function.update_apply, hef]

lemma cls_add_ne {c : E → Option (Fin a)} {f : E} {i j : Fin a} (hij : j ≠ i) :
    cls (Function.update c f (some i)) j ⊆ cls c j := by
  intro e he
  by_cases hef : e = f
  · subst hef; simp [cls] at he; exact absurd he.symm hij
  · simpa [cls, Function.update_apply, hef] using he

lemma valid_add {c : E → Option (Fin a)} (hc : Valid ends c) {f : E} (hf : c f = none)
    {x y : V} (hxy : ends f = s(x, y)) {i : Fin a} (hn : ¬ Conn ends (cls c i) x y) :
    Valid ends (Function.update c f (some i)) := by
  intro j
  by_cases hij : j = i
  · subst hij
    rw [cls_add_self]
    exact (hc j).insert_edge (by simp [cls, hf]) hxy hn
  · exact (hc j).mono (cls_add_ne hij)

lemma cov_add [Fintype E] {c : E → Option (Fin a)} {f : E} (hf : c f = none) {i : Fin a} :
    cov (Function.update c f (some i)) = cov c + 1 := by
  unfold cov
  have : (Finset.univ.filter fun e => Function.update c f (some i) e ≠ none) =
      insert f (Finset.univ.filter fun e => c e ≠ none) := by
    ext e; by_cases hef : e = f
    · subst hef; simp
    · simp [Function.update_apply, hef]
  rw [this, Finset.card_insert_of_notMem (by simp [hf])]

lemma step_valid {c c' : E → Option (Fin a)} (hc : Valid ends c) (h : Step ends c c') :
    Valid ends c' := by
  obtain ⟨f, g, i, hf, hg, hn, rfl⟩ := h
  have hgf : g ≠ f := by rintro rfl; rw [hf] at hg; exact absurd hg (by simp)
  have hc' : Valid ends (Function.update c g none) := by
    intro j
    refine (hc j).mono ?_
    intro e he
    by_cases heg : e = g
    · subst heg; simp [cls] at he
    · simpa [cls, Function.update_apply, heg] using he
  obtain ⟨x, y, hxy⟩ := sym2_exists (ends f)
  apply valid_add hc' (by simp [Function.update_apply, hgf.symm, hf]) hxy
  have : cls (Function.update c g none) i = cls c i \ {g} := by
    ext e; by_cases heg : e = g
    · subst heg; simp [cls]
    · simp [cls, Function.update_apply, heg]
  rw [this]; exact hn x y hxy

lemma step_cov [Fintype E] {c c' : E → Option (Fin a)} (h : Step ends c c') : cov c' = cov c := by
  obtain ⟨f, g, i, hf, hg, _, rfl⟩ := h
  have hgf : g ≠ f := by rintro rfl; rw [hf] at hg; exact absurd hg (by simp)
  rw [cov_add (by simp [Function.update_apply, hgf.symm, hf])]
  unfold cov
  have : (Finset.univ.filter fun e => c e ≠ none) =
      insert g (Finset.univ.filter fun e => Function.update c g none e ≠ none) := by
    ext e; by_cases heg : e = g
    · subst heg; simp [hg]
    · simp [Function.update_apply, heg]
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- Sufficiency (Nash-Williams). -/
theorem suff [Fintype V] [Fintype E] (hloop : ∀ e, ¬ (ends e).IsDiag) (ha : 1 ≤ a)
    (hcond : ∀ S : Finset V, 2 ≤ S.card → mEdgeCount ends S ≤ a * (S.card - 1)) :
    ∃ c : E → Fin a, ∀ i, Fr ends {e | c e = i} := by
  obtain ⟨c0, hc0v, hc0max⟩ : ∃ c0 : E → Option (Fin a), Valid ends c0 ∧
      ∀ c, Valid ends c → cov c ≤ cov c0 := by
    obtain ⟨c0, hc0, hmax⟩ := (Finset.univ.filter (fun c : E → Option (Fin a) =>
      Valid ends c)).exists_max_image cov
      ⟨fun _ => none, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i e he; simp [cls] at he⟩
    exact ⟨c0, (Finset.mem_filter.1 hc0).2,
      fun c hc => hmax c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)⟩
  suffices htot : ∀ e, c0 e ≠ none by
    refine ⟨fun e => (c0 e).getD ⟨0, ha⟩, fun i => ?_⟩
    have : {e | (c0 e).getD ⟨0, ha⟩ = i} = cls c0 i := by
      ext e; simp only [cls, Set.mem_ofPred_eq]
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (htot e)
      rw [hj]; simp
    rw [this]; exact hc0v i
  intro e0 he0
  have hRinv : ∀ c, Relation.ReflTransGen (Step ends) c0 c → Valid ends c ∧ cov c = cov c0 := by
    intro c hc
    induction hc with
    | refl => exact ⟨hc0v, rfl⟩
    | tail _ hst ih => exact ⟨step_valid ih.1 hst, (step_cov hst).trans ih.2⟩
  have hA : ∀ c, Relation.ReflTransGen (Step ends) c0 c → ∀ f, c f = none → ∀ x y,
      ends f = s(x, y) → ∀ i, Conn ends (cls c i) x y := by
    intro c hc f hf x y hxy i
    by_contra hn
    have hv := valid_add (hRinv c hc).1 hf hxy hn
    have := hc0max _ hv
    rw [cov_add hf, (hRinv c hc).2] at this
    omega
  obtain ⟨E0, hE0⟩ : ∃ E0 : Set E,
      E0 = {e | ∃ c, Relation.ReflTransGen (Step ends) c0 c ∧ c e = none} := ⟨_, rfl⟩
  have hB : ∀ c, Relation.ReflTransGen (Step ends) c0 c → ∀ f, c f = none → ∀ x y,
      ends f = s(x, y) → ∀ i, Conn ends (cls c i ∩ E0) x y := by
    intro c hc f hf x y hxy i
    have h1 := Fr.bridge_conn x y (Set.toFinset (cls c i)) (by simpa using (hRinv c hc).1 i)
      (by simpa using hA c hc f hf x y hxy i)
    simp only [Set.coe_toFinset] at h1
    refine h1.mono ?_
    rintro g ⟨hg, hgn⟩
    have hg' : c g = some i := hg
    have hgf : g ≠ f := by rintro rfl; rw [hf] at hg'; exact absurd hg' (by simp)
    refine ⟨hg, ?_⟩
    rw [hE0]
    refine ⟨Function.update (Function.update c g none) f (some i),
      Relation.ReflTransGen.tail hc ⟨f, g, i, hf, hg', ?_, rfl⟩, ?_⟩
    · intro x' y' h' hc'
      exact hgn (Conn.of_sym2 (h'.symm.trans hxy) hc')
    · simp [Function.update_apply, hgf]
  have hC : ∀ c, Relation.ReflTransGen (Step ends) c0 c → ∀ i u v,
      Conn ends (cls c i ∩ E0) u v → Conn ends (cls c0 i ∩ E0) u v := by
    intro c hc
    induction hc with
    | refl => exact fun _ _ _ h => h
    | @tail c1 c2 hR hst ih =>
      obtain ⟨f, g, j, hf, hg, _, rfl⟩ := hst
      intro i u v h
      apply ih i u v
      obtain ⟨x, y, hxy⟩ := sym2_exists (ends f)
      refine conn_insert_of_conn (T := cls c1 i ∩ E0) subset_rfl hxy
        (hB c1 hR f hf x y hxy i) (h.mono ?_)
      rintro e ⟨he1, he2⟩
      by_cases hef : e = f
      · exact Or.inl hef
      · right; refine ⟨?_, he2⟩
        by_cases heg : e = g
        · subst heg; simp [cls, Function.update_apply, hef] at he1
        · simpa [cls, Function.update_apply, hef, heg] using he1
  obtain ⟨x0, y0, hxy0⟩ := sym2_exists (ends e0)
  have hne : x0 ≠ y0 := fun h => hloop e0 (by rw [hxy0, h]; exact Sym2.mk_isDiag_iff.2 rfl)
  have he0E : e0 ∈ E0 := by rw [hE0]; exact ⟨c0, Relation.ReflTransGen.refl, he0⟩
  let U : Finset V := Finset.univ.filter (fun v => Conn ends E0 x0 v)
  have hD : ∀ i, ∀ v, Conn ends E0 x0 v → Conn ends (cls c0 i ∩ E0) x0 v := by
    intro i v hv
    induction hv with
    | refl => exact Conn.refl' _ _
    | @tail w v _ hst ih =>
      obtain ⟨f, hf, hfw⟩ := hst
      rw [hE0] at hf
      obtain ⟨c, hc, hcf⟩ := hf
      exact ih.trans (hC c hc i w v (hB c hc f hcf w v hfw i))
  let K : Fin a → Finset E := fun i => Finset.univ.filter (fun g =>
    g ∈ {e | e ∈ cls c0 i ∩ E0 ∧ ∀ z ∈ ends e, Conn ends (cls c0 i ∩ E0) x0 z})
  have hKcard : ∀ i, U.card ≤ (K i).card + 1 := by
    intro i
    apply card_le_of_conn (K i) U x0 (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; exact Conn.refl' _ _)
    · intro e he z hz
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (he.2 z hz).mono Set.inter_subset_right
    · intro v hv
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have := conn_restrict (hD i v hv)
      refine this.mono ?_
      intro e he
      simpa [K] using he
  have hU2 : 2 ≤ U.card := by
    have : ({x0, y0} : Finset V) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl
      · exact Conn.refl' _ _
      · exact Conn.of_edge he0E hxy0
    simpa [Finset.card_pair hne] using Finset.card_le_card this
  have hKc : ∀ i, ∀ e ∈ K i, c0 e = some i := by
    intro i e he
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact he.1.1
  have hdisj : (↑(Finset.univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint K := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    exact hij (Option.some_injective _ ((hKc i e hi).symm.trans (hKc j e hj)))
  have he0K : e0 ∉ Finset.univ.biUnion K := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
    rw [hKc i e0 hi] at he0; exact absurd he0 (by simp)
  have hcount : a * (U.card - 1) + 1 ≤ mEdgeCount ends U := by
    unfold mEdgeCount
    calc a * (U.card - 1) + 1 ≤ (∑ i, (K i).card) + 1 := by
          have : ∑ _i : Fin a, (U.card - 1) ≤ ∑ i, (K i).card :=
            Finset.sum_le_sum (fun i _ => by have := hKcard i; omega)
          simpa using this
      _ = (insert e0 (Finset.univ.biUnion K)).card := by
          rw [Finset.card_insert_of_notMem he0K, Finset.card_biUnion hdisj]
      _ ≤ _ := by
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.1 he with rfl | he
          · intro z hz
            rw [hxy0, Sym2.mem_iff] at hz
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hz with rfl | rfl
            · exact Conn.refl' _ _
            · exact Conn.of_edge he0E hxy0
          · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 he
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
            intro z hz
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (hi.2 z hz).mono Set.inter_subset_right
  have := hcond U hU2
  omega

/-- Necessity. -/
theorem nec [Fintype V] [Fintype E] (c : E → Fin a) (hc : ∀ i, MIsForest ends {e | c e = i})
    (S : Finset V) (hS : 2 ≤ S.card) : mEdgeCount ends S ≤ a * (S.card - 1) := by
  unfold mEdgeCount
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun e _ => Finset.mem_univ _)]
  calc _ ≤ ∑ _i : Fin a, (S.card - 1) := Finset.sum_le_sum (fun i _ => by
          have := card_le_of_forest (hc i) ((Finset.univ.filter
            fun e => ∀ v ∈ ends e, v ∈ S).filter fun e => c e = i)
            (by intro e he; simp at he; exact he.2) S hSne
            (by intro e he z hz; simp at he; exact he.1 z hz)
          refine le_trans (Finset.card_le_card ?_) (Nat.le_sub_of_add_le this)
          intro e he; simpa using he)
    _ = a * (S.card - 1) := by simp

end Colouring

end Sol_ZEG_NW

open ZeroExtensionGap in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (a : ℕ) (ha : 1 ≤ a) :
    (∃ c : E → Fin a, ∀ i, MIsForest ends {e | c e = i}) ↔
      ∀ S : Finset V, 2 ≤ S.card →
        (mEdgeCount ends S : ℝ) ≤ (a : ℝ) * ((S.card : ℝ) - 1) := by
  constructor
  · rintro ⟨c, hc⟩ S hS
    have := Sol_ZEG_NW.nec c hc S hS
    have h1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
  · intro h
    obtain ⟨c, hc⟩ := Sol_ZEG_NW.suff (ends := ends) hloop ha (fun S hS => by
      have h1 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have := h S hS
      rw [← h1] at this
      exact_mod_cast this)
    exact ⟨c, fun i => (hc i).isForest hloop⟩
