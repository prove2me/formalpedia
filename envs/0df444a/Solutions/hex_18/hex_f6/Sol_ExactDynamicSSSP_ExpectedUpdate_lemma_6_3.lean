-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:15.725913+00:00
-- url     : https://prove2.me/submissions/05dd6920-67b8-4963-9c0b-f2d80b83ab9e

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Theorems.hex_a5.hex_bd.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_1
import Theorems.hex_47.hex_e8.Thm_ExactDynamicSSSP_ExpectedUpdate_update_engine
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv
import Theorems.hex_05.hex_ff.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_2
import Theorems.hex_92.hex_97.Thm_ExactDynamicSSSP_ExpectedUpdate_spt_unique_ae


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

instance instMSOption {α : Type} [Countable α] : MeasurableSpace (Option α) := ⊤
instance instDMSOption {α : Type} [Countable α] : DiscreteMeasurableSpace (Option α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance instMSList {α : Type} [Countable α] : MeasurableSpace (List α) := ⊤
instance instDMSList {α : Type} [Countable α] : DiscreteMeasurableSpace (List α) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section Generic
variable {X Y Δ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Δ]

theorem meas_factor [Countable Δ] [MeasurableSingletonClass Δ] (D : X → Δ) (hD : Measurable D)
    (F : X → Y) (hF : ∀ x y, D x = D y → F x = F y) : Measurable F := by
  intro S _
  have : F ⁻¹' S = D ⁻¹' (D '' (F ⁻¹' S)) := by
    ext x; constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      show F x ∈ S
      rw [← hF y x hyx]; exact hy
  rw [this]
  exact hD (Set.to_countable _).measurableSet

theorem meas_fibers {Δ : Type*} [MeasurableSpace Δ] [Countable Δ] [MeasurableSingletonClass Δ]
    (f : X → Δ) (hf : Measurable f) (F : X → Y)
    (h : ∀ b, ∃ g : X → Y, Measurable g ∧ ∀ a, f a = b → F a = g a) : Measurable F := by
  choose g hg hgF using h
  have : F = fun a => g (f a) a := funext fun a => hgF _ a rfl
  rw [this]
  have : Measurable (fun p : X × Δ => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hg b)
  exact this.comp (measurable_id.prodMk hf)

theorem meas_foldl {Ω σ β : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    (f : Ω → σ → β → σ) (hf : ∀ b, Measurable (fun p : Ω × σ => f p.1 p.2 b)) :
    ∀ (l : List β) (init : Ω → σ), Measurable init →
      Measurable (fun ω => l.foldl (f ω) (init ω))
  | [], init, hi => by simpa using hi
  | b :: l, init, hi => by
    simp only [List.foldl_cons]
    exact meas_foldl f hf l (fun ω => f ω (init ω) b) ((hf b).comp (measurable_id.prodMk hi))

theorem meas_update_pi {ι : Type*} [DecidableEq ι] {β : Type*} [MeasurableSpace β]
    {f : X → ι → β} {g : X → β} (hf : Measurable f) (hg : Measurable g) (i : ι) :
    Measurable (fun x => Function.update (f x) i (g x)) := by
  rw [measurable_pi_iff]
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hg
  · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hf

theorem meas_ite_set {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if p x then f x else g x) :=
  Measurable.ite hp hf hg

end Generic

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}


def genc (G : WDigraph n) : Fin n → Fin n → ℝ≥0∞ := fun x y => G.ewt x y

instance instMSGraph : MeasurableSpace (WDigraph n) := MeasurableSpace.comap genc inferInstance

theorem meas_genc : Measurable (genc : WDigraph n → _) := comap_measurable _

theorem meas_ewt (x y : Fin n) : Measurable (fun G : WDigraph n => G.ewt x y) :=
  (measurable_pi_apply y).comp ((measurable_pi_apply x).comp meas_genc)

theorem meas_graph_iff {X : Type*} [MeasurableSpace X] {f : X → WDigraph n} :
    Measurable f ↔ ∀ x y, Measurable (fun a => (f a).ewt x y) := by
  rw [measurable_comap_iff]
  constructor
  · intro h x y; exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp h)
  · intro h; rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y; exact h x y

def adj (G : WDigraph n) : Fin n → Fin n → Bool := fun x y => (G.wt x y).isSome

theorem isSome_iff_ewt (G : WDigraph n) (x y : Fin n) :
    (G.wt x y).isSome = true ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none]; simp
  · simp only [Option.isSome_some]; simp

theorem meas_adj : Measurable (adj : WDigraph n → _) := by
  rw [measurable_pi_iff]; intro x; rw [measurable_pi_iff]; intro y
  apply measurable_to_bool
  have : (fun G : WDigraph n => adj G x y) ⁻¹' {true} = (fun G => G.ewt x y) ⁻¹' {⊤}ᶜ := by
    ext G; simp [adj, isSome_iff_ewt]
  rw [this]
  exact meas_ewt x y (measurableSet_singleton _).compl

theorem graph_factor {Y : Type*} [MeasurableSpace Y] (F : WDigraph n → Y)
    (hF : ∀ G G', adj G = adj G' → F G = F G') : Measurable F :=
  meas_factor adj meas_adj F hF

theorem adj_eq {G G' : WDigraph n} (h : adj G = adj G') (a b : Fin n) :
    (G.wt a b).isSome = (G'.wt a b).isSome := congrFun (congrFun h a) b

theorem meas_outList : Measurable (fun G : WDigraph n => fun x => G.outList x) :=
  graph_factor _ (fun G G' h => by
    funext x
    simp only [WDigraph.outList, WDigraph.Adj, adj_eq h])

theorem meas_inList : Measurable (fun G : WDigraph n => fun x => G.inList x) :=
  graph_factor _ (fun G G' h => by
    funext x
    simp only [WDigraph.inList, WDigraph.Adj, adj_eq h])

theorem meas_numArcs : Measurable (fun G : WDigraph n => G.numArcs) :=
  graph_factor _ (fun G G' h => by
    simp only [WDigraph.numArcs, WDigraph.arcs, WDigraph.Adj, adj_eq h])

theorem meas_wt_isSome (u v : Fin n) : Measurable (fun G : WDigraph n => (G.wt u v).isSome) :=
  (measurable_pi_apply v).comp ((measurable_pi_apply u).comp meas_adj)

theorem ewt_setArc (G : WDigraph n) (u v : Fin n) (o : Option ℝ≥0) (x y : Fin n) :
    (G.setArc u v o).ewt x y =
      if x = u ∧ y = v ∧ u ≠ v then (match o with | some w => (w : ℝ≥0∞) | none => ⊤)
      else G.ewt x y := by
  unfold WDigraph.ewt WDigraph.setArc
  dsimp only
  split_ifs <;> rfl

theorem meas_setArc_some {X : Type*} [MeasurableSpace X] {G : X → WDigraph n} {w : X → ℝ≥0}
    (hG : Measurable G) (hw : Measurable w) (u v : Fin n) :
    Measurable (fun a => (G a).setArc u v (some (w a))) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_setArc]
  by_cases h : x = u ∧ y = v ∧ u ≠ v
  · simp only [h, and_self, if_true, ne_eq, not_false_eq_true]
    exact measurable_coe_nnreal_ennreal.comp hw
  · simp only [h, if_false]; exact (meas_ewt x y).comp hG

theorem meas_setArc_none {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) (u v : Fin n) :
    Measurable (fun a => (G a).setArc u v none) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_setArc]
  by_cases h : x = u ∧ y = v ∧ u ≠ v
  · simp only [h, and_self, if_true, ne_eq, not_false_eq_true]; exact measurable_const
  · simp only [h, if_false]; exact (meas_ewt x y).comp hG


abbrev HDisc (n : ℕ) := (Fin n → Bool) × (Fin n → Option (Fin n)) × (Fin n → List (Fin n)) ×
  (Fin n → Bool) × List (Fin n) × Option (Fin n)

def hdisc (h : FibHeap n) : HDisc n :=
  (h.present, h.parent, h.children, h.marked, h.roots, h.minimum)

instance instMSHeap : MeasurableSpace (FibHeap n) :=
  MeasurableSpace.comap (fun h : FibHeap n => (h.key, hdisc h)) inferInstance

theorem meas_heap_enc : Measurable (fun h : FibHeap n => (h.key, hdisc h)) := comap_measurable _

theorem meas_key : Measurable (fun h : FibHeap n => h.key) := meas_heap_enc.fst
theorem meas_hdisc : Measurable (fun h : FibHeap n => hdisc h) := meas_heap_enc.snd

theorem meas_key_apply (x : Fin n) : Measurable (fun h : FibHeap n => h.key x) :=
  (measurable_pi_apply x).comp meas_key

theorem meas_heap_iff {X : Type*} [MeasurableSpace X] {f : X → FibHeap n} :
    Measurable f ↔ Measurable (fun a => (f a).key) ∧ Measurable (fun a => hdisc (f a)) := by
  rw [measurable_comap_iff]
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

theorem meas_heap_of {X : Type*} [MeasurableSpace X] {Δ : Type*} [MeasurableSpace Δ] [Countable Δ]
    [MeasurableSingletonClass Δ] {f : X → FibHeap n} (D : X → Δ) (hD : Measurable D)
    (hk : Measurable (fun a => (f a).key)) (hd : ∀ a b, D a = D b → hdisc (f a) = hdisc (f b)) :
    Measurable f :=
  meas_heap_iff.2 ⟨hk, meas_factor D hD _ hd⟩


instance instMSDS : MeasurableSpace (DS n) :=
  MeasurableSpace.comap (fun ds : DS n => (ds.graph, ds.src, ds.d, ds.par, ds.valid, ds.heap))
    inferInstance

theorem meas_ds_enc : Measurable
    (fun ds : DS n => (ds.graph, ds.src, ds.d, ds.par, ds.valid, ds.heap)) := comap_measurable _

@[fun_prop] theorem meas_ds_graph : Measurable (fun ds : DS n => ds.graph) := meas_ds_enc.fst
@[fun_prop] theorem meas_ds_src : Measurable (fun ds : DS n => ds.src) := meas_ds_enc.snd.fst
@[fun_prop] theorem meas_ds_d : Measurable (fun ds : DS n => ds.d) := meas_ds_enc.snd.snd.fst
@[fun_prop] theorem meas_ds_par : Measurable (fun ds : DS n => ds.par) :=
  meas_ds_enc.snd.snd.snd.fst
@[fun_prop] theorem meas_ds_valid : Measurable (fun ds : DS n => ds.valid) :=
  meas_ds_enc.snd.snd.snd.snd.fst
@[fun_prop] theorem meas_ds_heap : Measurable (fun ds : DS n => ds.heap) :=
  meas_ds_enc.snd.snd.snd.snd.snd

@[fun_prop] theorem meas_ds_mk {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    {s : X → Fin n} {d : X → Fin n → ℝ≥0∞} {p : X → Fin n → Option (Fin n)}
    {v : X → Fin n → Bool} {h : X → FibHeap n} (hG : Measurable G) (hs : Measurable s)
    (hd : Measurable d) (hp : Measurable p) (hv : Measurable v) (hh : Measurable h) :
    Measurable (fun a => DS.mk (G a) (s a) (d a) (p a) (v a) (h a)) :=
  measurable_comap_iff.2 (hG.prodMk (hs.prodMk (hd.prodMk (hp.prodMk (hv.prodMk hh)))))

abbrev DDisc (n : ℕ) := Fin n × (Fin n → Option (Fin n)) × (Fin n → Bool) ×
  (Fin n → Fin n → Bool) × HDisc n

def ddisc (ds : DS n) : DDisc n := (ds.src, ds.par, ds.valid, adj ds.graph, hdisc ds.heap)

theorem meas_ddisc : Measurable (ddisc : DS n → DDisc n) :=
  meas_ds_src.prodMk (meas_ds_par.prodMk (meas_ds_valid.prodMk
    ((meas_adj.comp meas_ds_graph).prodMk (meas_hdisc.comp meas_ds_heap))))

instance instMSRun : MeasurableSpace (Run n) :=
  MeasurableSpace.comap (fun r : Run n => (r.ds, r.cost, r.processed, r.scanned)) inferInstance

theorem meas_run_enc : Measurable (fun r : Run n => (r.ds, r.cost, r.processed, r.scanned)) :=
  comap_measurable _

@[fun_prop] theorem meas_run_ds : Measurable (fun r : Run n => r.ds) := meas_run_enc.fst
@[fun_prop] theorem meas_run_cost : Measurable (fun r : Run n => r.cost) := meas_run_enc.snd.fst
@[fun_prop] theorem meas_run_processed : Measurable (fun r : Run n => r.processed) :=
  meas_run_enc.snd.snd.fst
@[fun_prop] theorem meas_run_scanned : Measurable (fun r : Run n => r.scanned) :=
  meas_run_enc.snd.snd.snd

@[fun_prop] theorem meas_run_mk {X : Type*} [MeasurableSpace X] {d : X → DS n} {c : X → ℕ}
    {P : X → Finset (Fin n)} {E : X → Finset (Fin n × Fin n)} (hd : Measurable d)
    (hc : Measurable c) (hP : Measurable P) (hE : Measurable E) :
    Measurable (fun a => Run.mk (d a) (c a) (P a) (E a)) :=
  measurable_comap_iff.2 (hd.prodMk (hc.prodMk (hP.prodMk hE)))

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem mset_factor {X Δ : Type*} [MeasurableSpace X] [MeasurableSpace Δ] [Countable Δ]
    [MeasurableSingletonClass Δ] (D : X → Δ) (hD : Measurable D) (p : X → Prop)
    (h : ∀ a b, D a = D b → p a = p b) : MeasurableSet {a | p a} :=
  measurableSet_setOfPred.2 (meas_factor D hD p h)

theorem meas_heap_disc (f : FibHeap n → FibHeap n) (hk : ∀ h, (f h).key = h.key)
    (hd : ∀ a b, hdisc a = hdisc b → hdisc (f a) = hdisc (f b)) : Measurable f :=
  meas_heap_of hdisc meas_hdisc (by simp only [hk]; exact meas_key) hd

theorem meas_offerMin (x : Fin n) : Measurable (fun h : FibHeap n => h.offerMin x) := by
  have hm : Measurable (fun h : FibHeap n => { h with minimum := some x }) :=
    meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc])
  refine meas_fibers (fun h : FibHeap n => h.minimum)
    (meas_factor hdisc meas_hdisc _ (fun a b hab => by simp_all [hdisc])) _ (fun b => ?_)
  cases b with
  | none => exact ⟨_, hm, fun h hh => by simp [FibHeap.offerMin, hh]⟩
  | some m =>
    refine ⟨fun h => if h.key x < h.key m then { h with minimum := some x } else h,
      Measurable.ite (measurableSet_lt (meas_key_apply x) (meas_key_apply m)) hm measurable_id,
      fun h hh => by simp [FibHeap.offerMin, hh]⟩

theorem meas_cut (x p : Fin n) : Measurable (fun h : FibHeap n => h.cut x p) :=
  meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc, FibHeap.cut])

theorem meas_link (x p : Fin n) : Measurable (fun h : FibHeap n => h.link x p) :=
  meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc, FibHeap.link])


theorem meas_hd {Y : Type*} [MeasurableSpace Y] (F : FibHeap n → Y)
    (h : ∀ a b, hdisc a = hdisc b → F a = F b) : Measurable F :=
  meas_factor hdisc meas_hdisc F h

theorem meas_joint {X Q Δ Y : Type*} [MeasurableSpace X] [MeasurableSpace Q] [MeasurableSpace Δ]
    [MeasurableSpace Y] [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Q → Y)
    (hF : ∀ b, Measurable (F b)) {q : X → Q} {b : X → Δ} (hq : Measurable q)
    (hb : Measurable b) : Measurable (fun x => F (b x) (q x)) := by
  have : Measurable (fun p : Q × Δ => F p.2 p.1) :=
    measurable_from_prod_countable_left (fun b => hF b)
  exact this.comp (hq.prodMk hb)

theorem meas_nat2 {X : Type*} [MeasurableSpace X] (f : ℕ → ℕ → ℕ) {a b : X → ℕ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun x => f (a x) (b x)) :=
  (measurable_of_countable (fun p : ℕ × ℕ => f p.1 p.2)).comp (ha.prodMk hb)

theorem meas_cascadingCut : ∀ (fuel : ℕ) (y : Fin n),
    Measurable (fun h : FibHeap n => FibHeap.cascadingCut fuel h y)
  | 0, y => by
    simp only [FibHeap.cascadingCut]; exact measurable_id.prodMk measurable_const
  | fuel + 1, y => by
    refine meas_fibers (fun h : FibHeap n => h.parent y)
      (meas_hd _ (fun a b h => by simp_all [hdisc])) _ (fun b => ?_)
    cases b with
    | none =>
      exact ⟨fun h => (h, 0), measurable_id.prodMk measurable_const,
        fun h hh => by simp [FibHeap.cascadingCut, hh]⟩
    | some z =>
      have hc := (meas_cascadingCut fuel z).comp (meas_cut y z)
      refine ⟨fun h => if h.marked y = true then
          ((FibHeap.cascadingCut fuel (h.cut y z) z).1,
            (FibHeap.cascadingCut fuel (h.cut y z) z).2 + 1)
        else ({ h with marked := Function.update h.marked y true }, 0), ?_,
        fun h hh => by simp [FibHeap.cascadingCut, hh]⟩
      refine Measurable.ite (mset_factor hdisc meas_hdisc _ (fun a b h => by simp_all [hdisc]))
        ?_ ?_
      · exact hc.fst.prodMk (hc.snd.add_const 1)
      · exact (meas_heap_disc (fun h : FibHeap n => { h with marked := Function.update h.marked y true })
          (fun _ => rfl) (fun a b hab => by simp_all [hdisc])).prodMk measurable_const

theorem meas_insert (x : Fin n) :
    Measurable (fun q : FibHeap n × ℝ≥0∞ => q.1.insert x q.2) := by
  unfold FibHeap.insert
  have h1 : Measurable (fun q : FibHeap n × ℝ≥0∞ => ({ q.1 with
      key := Function.update q.1.key x q.2,
      present := Function.update q.1.present x true,
      parent := Function.update q.1.parent x none,
      children := Function.update q.1.children x [],
      marked := Function.update q.1.marked x false, roots := x :: q.1.roots } : FibHeap n)) :=
    meas_heap_of (fun q : FibHeap n × ℝ≥0∞ => hdisc q.1) (meas_hdisc.comp measurable_fst)
      (meas_update_pi (meas_key.comp measurable_fst) measurable_snd x)
      (fun a b hab => by simp_all [hdisc])
  exact ((meas_offerMin x).comp h1).prodMk measurable_const

theorem meas_decreaseKey (x : Fin n) :
    Measurable (fun q : FibHeap n × ℝ≥0∞ => q.1.decreaseKey x q.2) := by
  have h1 : Measurable (fun q : FibHeap n × ℝ≥0∞ =>
      ({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n)) :=
    meas_heap_of (fun q : FibHeap n × ℝ≥0∞ => hdisc q.1) (meas_hdisc.comp measurable_fst)
      (meas_update_pi (meas_key.comp measurable_fst) measurable_snd x)
      (fun a b hab => by simp_all [hdisc])
  refine meas_fibers (fun q : FibHeap n × ℝ≥0∞ => q.1.parent x)
    ((meas_hd (fun h : FibHeap n => h.parent x) (fun a b h => by simp_all [hdisc])).comp
      measurable_fst) _ (fun b => ?_)
  cases b with
  | none =>
    exact ⟨fun q => (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).offerMin x, 1),
      ((meas_offerMin x).comp h1).prodMk measurable_const,
      fun a ha => by simp [FibHeap.decreaseKey, ha]⟩
  | some p =>
    have hc := (meas_cascadingCut (n + 1) p).comp ((meas_cut x p).comp h1)
    refine ⟨fun q => if q.2 < Function.update q.1.key x q.2 p then
        (((FibHeap.cascadingCut (n + 1)
          (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).cut x p) p).1).offerMin x,
          3 + (FibHeap.cascadingCut (n + 1)
          (({ q.1 with key := Function.update q.1.key x q.2 } : FibHeap n).cut x p) p).2)
      else ({ q.1 with key := Function.update q.1.key x q.2 }, 2), ?_,
      fun a ha => by simp [FibHeap.decreaseKey, ha]⟩
    refine Measurable.ite (measurableSet_lt measurable_snd ((meas_key_apply p).comp h1)) ?_ ?_
    · exact ((meas_offerMin x).comp hc.fst).prodMk (measurable_const.add hc.snd)
    · exact h1.prodMk measurable_const

abbrev Tbl (n : ℕ) := ℕ → Option (Fin n)

theorem meas_tableInsert : ∀ (fuel : ℕ) (r : Fin n) (d : ℕ),
    Measurable (fun q : FibHeap n × Tbl n => FibHeap.tableInsert fuel q.1 q.2 r d)
  | 0, r, d => by
    simp only [FibHeap.tableInsert]
    exact measurable_fst.prodMk ((meas_update_pi measurable_snd measurable_const d).prodMk
      measurable_const)
  | fuel + 1, r, d => by
    refine meas_fibers (fun q : FibHeap n × Tbl n => q.2 d)
      ((measurable_pi_apply d).comp measurable_snd) _ (fun b => ?_)
    cases b with
    | none =>
      exact ⟨fun q => (q.1, Function.update q.2 d (some r), d, 0),
        measurable_fst.prodMk ((meas_update_pi measurable_snd measurable_const d).prodMk
          measurable_const),
        fun q hq => by simp [FibHeap.tableInsert, hq]⟩
    | some o =>
      have hA := (meas_tableInsert fuel o (d + 1)).comp
        (((meas_link r o).comp measurable_fst).prodMk
          (meas_update_pi (g := fun _ => none) measurable_snd measurable_const d))
      have hB := (meas_tableInsert fuel r (d + 1)).comp
        (((meas_link o r).comp measurable_fst).prodMk
          (meas_update_pi (g := fun _ => none) measurable_snd measurable_const d))
      refine ⟨fun q => if q.1.key o < q.1.key r then
          ((FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.2.1,
           (FibHeap.tableInsert fuel (q.1.link r o) (Function.update q.2 d none) o (d + 1)).2.2.2
             + 1)
        else
          ((FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.2.1,
           (FibHeap.tableInsert fuel (q.1.link o r) (Function.update q.2 d none) r (d + 1)).2.2.2
             + 1), ?_, fun q hq => ?_⟩
      · refine Measurable.ite (measurableSet_lt ((meas_key_apply o).comp measurable_fst)
          ((meas_key_apply r).comp measurable_fst)) ?_ ?_
        · exact hA.fst.prodMk (hA.snd.fst.prodMk (hA.snd.snd.fst.prodMk
            (hA.snd.snd.snd.add_const 1)))
        · exact hB.fst.prodMk (hB.snd.fst.prodMk (hB.snd.snd.fst.prodMk
            (hB.snd.snd.snd.add_const 1)))
      · simp only [FibHeap.tableInsert, hq]
        split_ifs <;> rfl

theorem meas_consolidateRoots (fuel : ℕ) : ∀ l : List (Fin n),
    Measurable (fun q : FibHeap n × Tbl n × ℕ × ℕ =>
      FibHeap.consolidateRoots fuel l q.1 q.2.1 q.2.2.1 q.2.2.2)
  | [] => by
    simp only [FibHeap.consolidateRoots]
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      measurable_snd.snd.snd))
  | r :: rs => by
    simp only [FibHeap.consolidateRoots]
    have hT : Measurable (fun q : FibHeap n × Tbl n × ℕ × ℕ =>
        FibHeap.tableInsert fuel q.1 q.2.1 r (q.1.children r).length) :=
      meas_joint (fun d (q' : FibHeap n × Tbl n) => FibHeap.tableInsert fuel q'.1 q'.2 r d)
        (fun d => meas_tableInsert fuel r d) (measurable_fst.prodMk measurable_snd.fst)
        ((meas_hd (fun h : FibHeap n => (h.children r).length)
          (fun a b h => by simp_all [hdisc])).comp measurable_fst)
    exact (meas_consolidateRoots fuel rs).comp (hT.fst.prodMk (hT.snd.fst.prodMk
      ((meas_nat2 max measurable_snd.snd.fst (hT.snd.snd.fst.add_const 1)).prodMk
        (meas_nat2 (· + ·) (measurable_snd.snd.snd.add_const 1) hT.snd.snd.snd))))

theorem meas_filterMap_range :
    Measurable (fun p : Tbl n × ℕ => (List.range p.2).filterMap p.1) := by
  refine meas_fibers (fun p : Tbl n × ℕ => p.2) measurable_snd _ (fun m => ?_)
  refine ⟨fun p => (List.range m).filterMap p.1, ?_, fun p hp => by rw [hp]⟩
  refine meas_factor (fun p : Tbl n × ℕ => fun i : Fin m => p.1 i)
    (measurable_pi_lambda _ (fun i => (measurable_pi_apply (i : ℕ)).comp measurable_fst)) _
    (fun a b hab => ?_)
  apply List.filterMap_congr
  intro x hx
  have := congrFun hab ⟨x, List.mem_range.1 hx⟩
  exact this

theorem meas_deleteMin : Measurable (fun h : FibHeap n => h.deleteMin) := by
  refine meas_fibers (fun h : FibHeap n => h.minimum)
    (meas_hd _ (fun a b h => by simp_all [hdisc])) _ (fun b => ?_)
  cases b with
  | none =>
    exact ⟨fun h => (h, none, 1), measurable_id.prodMk measurable_const,
      fun h hh => by simp [FibHeap.deleteMin, hh]⟩
  | some z =>
    refine ⟨fun h => FibHeap.deleteMin { h with minimum := some z }, ?_, fun h hh => ?_⟩
    swap
    · congr 1
      cases h; simp_all
    simp only [FibHeap.deleteMin]
    have h1 : Measurable (fun h : FibHeap n => ({ h with
        present := Function.update h.present z false,
        children := Function.update h.children z [],
        parent := fun y => if y ∈ h.children z then none else h.parent y,
        marked := fun y => if y ∈ h.children z then false else h.marked y,
        roots := [], minimum := none } : FibHeap n)) :=
      meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc])
    have hR : Measurable (fun h : FibHeap n => FibHeap.consolidateRoots (n + 1)
        (h.roots.erase z ++ h.children z) ({ h with
        present := Function.update h.present z false,
        children := Function.update h.children z [],
        parent := fun y => if y ∈ h.children z then none else h.parent y,
        marked := fun y => if y ∈ h.children z then false else h.marked y,
        roots := [], minimum := none } : FibHeap n) (fun _ => none) 0 0) :=
      meas_joint (fun l (q : FibHeap n × Tbl n × ℕ × ℕ) =>
          FibHeap.consolidateRoots (n + 1) l q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun l => meas_consolidateRoots (n + 1) l)
        (h1.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))
        (meas_hd _ (fun a b h => by simp_all [hdisc]))
    have hN := meas_filterMap_range.comp (hR.snd.fst.prodMk hR.snd.snd.fst)
    have hF : ∀ l : List (Fin n), Measurable (fun h : FibHeap n =>
        l.foldl FibHeap.offerMin { h with roots := l }) := fun l =>
      meas_foldl (fun (_ : FibHeap n) (h' : FibHeap n) (b : Fin n) => h'.offerMin b)
        (fun b => (meas_offerMin b).comp measurable_snd) l _
        (meas_heap_disc _ (fun _ => rfl) (fun a b hab => by simp_all [hdisc]))
    have hH := meas_joint (fun l (h : FibHeap n) => l.foldl FibHeap.offerMin { h with roots := l })
      hF hR.fst hN
    refine hH.prodMk (measurable_const.prodMk ?_)
    exact meas_nat2 (· + ·) (meas_nat2 (· + ·) (measurable_const.add
      (meas_hd (fun h : FibHeap n => (h.children z).length)
        (fun a b h => by simp_all [hdisc]))) hR.snd.snd.snd) hR.snd.snd.fst

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem meas_cf {X Δ Y : Type*} [MeasurableSpace X] [MeasurableSpace Δ] [MeasurableSpace Y]
    [Countable Δ] [MeasurableSingletonClass Δ] (F : Δ → Y) {g : X → Δ} (hg : Measurable g) :
    Measurable (fun x => F (g x)) :=
  (measurable_of_countable F).comp hg

theorem mset_cf {X Δ : Type*} [MeasurableSpace X] [MeasurableSpace Δ]
    [Countable Δ] [MeasurableSingletonClass Δ] (P : Δ → Prop) {g : X → Δ} (hg : Measurable g) :
    MeasurableSet {x | P (g x)} :=
  hg (Set.to_countable {d | P d}).measurableSet

theorem meas_present (y : Fin n) : Measurable (fun h : FibHeap n => h.present y) :=
  meas_hd (fun h : FibHeap n => h.present y) (fun a b h => by simp_all [hdisc])

abbrev RAcc (n : ℕ) := DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)

theorem meas_relaxArc (allowed : Bool) (x y : Fin n) :
    Measurable (relaxArc allowed x y : RAcc n → RAcc n) := by
  have hds : Measurable (fun acc : RAcc n => acc.1) := measurable_fst
  have hcand : Measurable (fun acc : RAcc n => acc.1.d x + acc.1.graph.ewt x y) :=
    ((measurable_pi_apply x).comp (meas_ds_d.comp hds)).add
      ((meas_ewt x y).comp (meas_ds_graph.comp hds))
  have hheap : Measurable (fun acc : RAcc n => acc.1.heap) := meas_ds_heap.comp hds
  have hc : Measurable (fun acc : RAcc n =>
      if acc.1.heap.present y = true then
        acc.1.heap.decreaseKey y (acc.1.d x + acc.1.graph.ewt x y)
      else acc.1.heap.insert y (acc.1.d x + acc.1.graph.ewt x y)) :=
    Measurable.ite (mset_cf (fun b : Bool => b = true) ((meas_present y).comp hheap))
      ((meas_decreaseKey y).comp (hheap.prodMk hcand))
      ((meas_insert y).comp (hheap.prodMk hcand))
  unfold relaxArc
  refine Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_lt hcand ((measurable_pi_apply y).comp (meas_ds_d.comp hds)))) ?_ ?_
  · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_update_pi (meas_ds_d.comp hds) hcand y)
        (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p y (some x))
          (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) hc.fst
    · exact (measurable_snd.fst.add_const 2).add hc.snd
    · exact meas_cf (fun P : Finset (Fin n) => insert y P) measurable_snd.snd.fst
    · exact meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd.snd
  · exact hds.prodMk ((measurable_snd.fst.add_const 1).prodMk (measurable_snd.snd.fst.prodMk
      (meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd.snd)))

abbrev LSt (n : ℕ) := DS n × Finset (Fin n) × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)

theorem meas_relaxLoop (inc : Bool) (A : Finset (Fin n)) : ∀ fuel : ℕ,
    Measurable (fun X : LSt n => relaxLoop inc A fuel X.1 X.2.1 X.2.2.1 X.2.2.2.1 X.2.2.2.2)
  | 0 => by
    simp only [relaxLoop]
    exact meas_run_mk measurable_fst measurable_snd.snd.fst measurable_snd.snd.snd.fst
      measurable_snd.snd.snd.snd
  | fuel + 1 => by
    have hds : Measurable (fun X : LSt n => X.1) := measurable_fst
    have hr : Measurable (fun X : LSt n => X.1.heap.deleteMin) :=
      meas_deleteMin.comp (meas_ds_heap.comp hds)
    refine meas_fibers (fun X : LSt n => (X.1.heap.deleteMin).2.1) hr.snd.fst _ (fun b => ?_)
    cases b with
    | none =>
      refine ⟨fun X => Run.mk { X.1 with heap := (X.1.heap.deleteMin).1 }
        (X.2.2.1 + (X.1.heap.deleteMin).2.2) X.2.2.2.1 X.2.2.2.2, ?_,
        fun X hX => by simp [relaxLoop, hX]⟩
      exact meas_run_mk (meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_ds_d.comp hds) (meas_ds_par.comp hds) (meas_ds_valid.comp hds) hr.fst)
        (measurable_snd.snd.fst.add hr.snd.snd) measurable_snd.snd.snd.fst
        measurable_snd.snd.snd.snd
    | some x =>
      have hds1 : Measurable (fun X : LSt n => ({ X.1 with
          heap := (X.1.heap.deleteMin).1,
          valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n)) :=
        meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
          (meas_ds_d.comp hds) (meas_ds_par.comp hds)
          (meas_cf (fun v : Fin n → Bool => if inc then Function.update v x true else v)
            (meas_ds_valid.comp hds)) hr.fst
      have hF : ∀ q : List (Fin n) × Finset (Fin n) × Fin n, Measurable (fun X : LSt n =>
          relaxLoop inc A fuel
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).1
            (insert x q.2.1)
            (X.2.2.1 + (X.1.heap.deleteMin).2.2 + (if inc then 2 else 0) +
              (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.1)
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.2.1
            (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.2.2) := by
        intro q
        have hacc := meas_foldl (fun (_ : LSt n) (acc : RAcc n) (y : Fin n) => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
          (fun y => (meas_relaxArc _ x y).comp measurable_snd) q.1 _
          (hds1.prodMk ((measurable_const : Measurable (fun _ : LSt n => (0 : ℕ))).prodMk
            (measurable_snd.snd.snd.fst.prodMk
            measurable_snd.snd.snd.snd)))
        have hc' : Measurable (fun X : LSt n => X.2.2.1 + (X.1.heap.deleteMin).2.2 +
            (if inc then 2 else 0) + (q.1.foldl (fun acc y => relaxArc
              (if inc then decide (y ∈ A ∧ y ∉ insert x q.2.1) else decide (y ≠ q.2.2)) x y acc)
              (({ X.1 with
                  heap := (X.1.heap.deleteMin).1,
                  valid := if inc then Function.update X.1.valid x true else X.1.valid } : DS n),
                0, X.2.2.2.1, X.2.2.2.2)).2.1) :=
          ((measurable_snd.snd.fst.add hr.snd.snd).add_const _).add hacc.snd.fst
        have hT := hacc.fst.prodMk ((measurable_const : Measurable (fun _ : LSt n => insert x q.2.1)).prodMk
          (hc'.prodMk (hacc.snd.snd.fst.prodMk hacc.snd.snd.snd)))
        exact (meas_relaxLoop inc A fuel).comp hT
      refine ⟨_, meas_joint _ hF measurable_id
        ((((measurable_pi_apply x).comp (meas_outList.comp (meas_ds_graph.comp hds)))).prodMk
          (measurable_snd.fst.prodMk (meas_ds_src.comp hds))), fun X hX => ?_⟩
      simp only [relaxLoop, hX]
      rfl

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

noncomputable section

theorem meas_decUpdate (u v : Fin n) (b : Bool) :
    Measurable (fun p : DS n × ℝ≥0 => decUpdate p.1 u v p.2 b) := by
  have hds : Measurable (fun p : DS n × ℝ≥0 => p.1) := measurable_fst
  have hG' : Measurable (fun p : DS n × ℝ≥0 => p.1.graph.setArc u v (some p.2)) :=
    meas_setArc_some (meas_ds_graph.comp hds) measurable_snd u v
  have hds0 : Measurable (fun p : DS n × ℝ≥0 =>
      ({ p.1 with graph := p.1.graph.setArc u v (some p.2) } : DS n)) :=
    meas_ds_mk hG' (meas_ds_src.comp hds) (meas_ds_d.comp hds) (meas_ds_par.comp hds)
      (meas_ds_valid.comp hds) (meas_ds_heap.comp hds)
  have hcand : Measurable (fun p : DS n × ℝ≥0 => p.1.d u + (p.2 : ℝ≥0∞)) :=
    ((measurable_pi_apply u).comp (meas_ds_d.comp hds)).add
      (measurable_coe_nnreal_ennreal.comp measurable_snd)
  have hi : Measurable (fun p : DS n × ℝ≥0 => p.1.heap.insert v (p.1.d u + (p.2 : ℝ≥0∞))) :=
    (meas_insert v).comp ((meas_ds_heap.comp hds).prodMk hcand)
  have hds1 : Measurable (fun p : DS n × ℝ≥0 => ({ p.1 with
      graph := p.1.graph.setArc u v (some p.2),
      d := Function.update p.1.d v (p.1.d u + (p.2 : ℝ≥0∞)),
      par := Function.update p.1.par v (some u),
      heap := (p.1.heap.insert v (p.1.d u + (p.2 : ℝ≥0∞))).1 } : DS n)) :=
    meas_ds_mk hG' (meas_ds_src.comp hds) (meas_update_pi (meas_ds_d.comp hds) hcand v)
      (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p v (some u))
        (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) hi.fst
  simp only [decUpdate]
  refine Measurable.ite (mset_cf (fun s : Fin n => v = s) (meas_ds_src.comp hds)) ?_
    (Measurable.ite (measurableSet_lt hcand ((measurable_pi_apply v).comp (meas_ds_d.comp hds)))
      ?_ ?_)
  · exact meas_run_mk hds0 measurable_const measurable_const measurable_const
  · exact (meas_relaxLoop false ∅ (n + 1)).comp (hds1.prodMk (measurable_const.prodMk
      ((measurable_const.add hi.snd).prodMk (measurable_const.prodMk measurable_const))))
  · exact meas_run_mk hds0 measurable_const measurable_const measurable_const

abbrev BAcc (n : ℕ) := DS n × ℕ × Finset (Fin n × Fin n)

theorem meas_boundaryScan (A : Finset (Fin n)) (y x : Fin n) :
    Measurable (fun acc : BAcc n => boundaryScan A y acc x) := by
  have hds : Measurable (fun acc : BAcc n => acc.1) := measurable_fst
  have hcand : Measurable (fun acc : BAcc n => acc.1.d x + acc.1.graph.ewt x y) :=
    ((measurable_pi_apply x).comp (meas_ds_d.comp hds)).add
      ((meas_ewt x y).comp (meas_ds_graph.comp hds))
  unfold boundaryScan
  refine Measurable.ite ((MeasurableSet.const _).inter
    (measurableSet_lt hcand ((measurable_pi_apply y).comp (meas_ds_d.comp hds)))) ?_ ?_
  · refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact meas_ds_mk (meas_ds_graph.comp hds) (meas_ds_src.comp hds)
        (meas_update_pi (meas_ds_d.comp hds) hcand y)
        (meas_cf (fun p : Fin n → Option (Fin n) => Function.update p y (some x))
          (meas_ds_par.comp hds)) (meas_ds_valid.comp hds) (meas_ds_heap.comp hds)
    · exact measurable_snd.fst.add_const 2
    · exact meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd
  · exact hds.prodMk ((measurable_snd.fst.add_const 1).prodMk
      (meas_cf (fun E : Finset (Fin n × Fin n) => insert (x, y) E) measurable_snd.snd))

def ds1F (A : Finset (Fin n)) (G' : WDigraph n) (ds : DS n) : DS n :=
  { ds with graph := G',
            d := fun y => if y ∈ A then ⊤ else ds.d y,
            par := fun y => if y ∈ A then none else ds.par y,
            valid := fun y => if y ∈ A then false else ds.valid y }

def bndF (A : Finset (Fin n)) (L : Fin n → List (Fin n)) (ds1 : DS n) : BAcc n :=
  ((List.finRange n).filter fun y => decide (y ∈ A)).foldl
    (fun acc y => (L y).foldl (boundaryScan A y) acc) (ds1, 0, ∅)

def insF (A : Finset (Fin n)) (bnd : BAcc n) : FibHeap n × ℕ :=
  ((List.finRange n).filter fun y => decide (y ∈ A)).foldl
      (fun (acc : FibHeap n × ℕ) y =>
        if bnd.1.d y < ⊤ then
          let r := acc.1.insert y (bnd.1.d y)
          (r.1, acc.2 + 1 + r.2)
        else (acc.1, acc.2 + 1))
      (bnd.1.heap, 0)

def tailF (A : Finset (Fin n)) (c1 : ℕ) (bnd : BAcc n) : Run n :=
  let ins := insF A bnd
  let r := relaxLoop true A (n + 1) { bnd.1 with heap := ins.1 } ∅ (c1 + bnd.2.1 + ins.2) ∅
    bnd.2.2
  ⟨r.ds, r.cost + A.card, A, r.scanned⟩

theorem incUpdate_eq (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) :
    incUpdate ds u v o =
      if ds.par v ≠ some u then
        ⟨{ ds with graph := ds.graph.setArc u v o }, 1 + (if o.isNone then 2 else 1), ∅, ∅⟩
      else tailF (subtree ds.src ds.par v)
        (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
          (if o.isNone then 2 else 1) + (subtree ds.src ds.par v).card)
        (bndF (subtree ds.src ds.par v) (fun y => (ds.graph.setArc u v o).inList y)
          (ds1F (subtree ds.src ds.par v) (ds.graph.setArc u v o) ds)) := rfl

theorem meas_ds1F (A : Finset (Fin n)) :
    Measurable (fun p : WDigraph n × DS n => ds1F A p.1 p.2) := by
  have hds : Measurable (fun p : WDigraph n × DS n => p.2) := measurable_snd
  unfold ds1F
  refine meas_ds_mk measurable_fst (meas_ds_src.comp hds) ?_
    (meas_cf (fun p : Fin n → Option (Fin n) => fun y => if y ∈ A then none else p y)
      (meas_ds_par.comp hds))
    (meas_cf (fun p : Fin n → Bool => fun y => if y ∈ A then false else p y)
      (meas_ds_valid.comp hds)) (meas_ds_heap.comp hds)
  rw [measurable_pi_iff]; intro y
  by_cases hy : y ∈ A
  · simp only [hy, if_true]; exact measurable_const
  · simp only [hy, if_false]; exact (measurable_pi_apply y).comp (meas_ds_d.comp hds)

theorem meas_bndF (A : Finset (Fin n)) (L : Fin n → List (Fin n)) : Measurable (bndF A L) := by
  unfold bndF
  refine meas_foldl (fun (_ : DS n) (acc : BAcc n) (y : Fin n) => (L y).foldl (boundaryScan A y) acc)
    (fun y => ?_) _ _ (measurable_id.prodMk measurable_const)
  exact meas_foldl (fun (_ : DS n × BAcc n) (acc : BAcc n) (x : Fin n) => boundaryScan A y acc x)
    (fun x => (meas_boundaryScan A y x).comp measurable_snd) (L y) _ measurable_snd

theorem meas_insF (A : Finset (Fin n)) : Measurable (insF A) := by
  unfold insF
  refine meas_foldl _ (fun y => ?_) _ _
    ((meas_ds_heap.comp measurable_fst).prodMk measurable_const)
  have hk : Measurable (fun p : BAcc n × (FibHeap n × ℕ) => p.1.1.d y) :=
    (measurable_pi_apply y).comp (meas_ds_d.comp (measurable_fst.comp measurable_fst))
  have hI := (meas_insert y).comp ((measurable_fst.comp measurable_snd).prodMk hk)
  refine Measurable.ite (measurableSet_lt hk measurable_const) ?_ ?_
  · exact hI.fst.prodMk ((measurable_snd.snd.add_const 1).add hI.snd)
  · exact measurable_snd.fst.prodMk (measurable_snd.snd.add_const 1)

theorem meas_tailF (A : Finset (Fin n)) :
    Measurable (fun p : ℕ × BAcc n => tailF A p.1 p.2) := by
  have hI : Measurable (fun p : ℕ × BAcc n => insF A p.2) := (meas_insF A).comp measurable_snd
  have hb : Measurable (fun p : ℕ × BAcc n => p.2.1) := measurable_snd.fst
  have hR : Measurable (fun p : ℕ × BAcc n => relaxLoop true A (n + 1)
      { p.2.1 with heap := (insF A p.2).1 } ∅ (p.1 + p.2.2.1 + (insF A p.2).2) ∅ p.2.2.2) :=
    (meas_relaxLoop true A (n + 1)).comp
    ((meas_ds_mk (meas_ds_graph.comp hb) (meas_ds_src.comp hb) (meas_ds_d.comp hb)
      (meas_ds_par.comp hb) (meas_ds_valid.comp hb) hI.fst).prodMk
      (measurable_const.prodMk (((measurable_fst.add measurable_snd.snd.fst).add hI.snd).prodMk
        (measurable_const.prodMk measurable_snd.snd.snd))))
  unfold tailF
  exact meas_run_mk (meas_run_ds.comp hR) ((meas_run_cost.comp hR).add_const _)
    measurable_const (meas_run_scanned.comp hR)

def incElse (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) : Run n :=
  tailF (subtree ds.src ds.par v)
    (1 + (subtree ds.src ds.par v).card + (subtree ds.src ds.par v).card +
      (if o.isNone then 2 else 1) + (subtree ds.src ds.par v).card)
    (bndF (subtree ds.src ds.par v) (fun y => (ds.graph.setArc u v o).inList y)
      (ds1F (subtree ds.src ds.par v) (ds.graph.setArc u v o) ds))

theorem incUpdate_eq' (ds : DS n) (u v : Fin n) (o : Option ℝ≥0) :
    incUpdate ds u v o =
      if ds.par v ≠ some u then
        ⟨{ ds with graph := ds.graph.setArc u v o }, 1 + (if o.isNone then 2 else 1), ∅, ∅⟩
      else incElse ds u v o := rfl

theorem meas_incUpdate (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {o : X → Option ℝ≥0} (hds : Measurable ds)
    (hG : Measurable (fun x => (ds x).graph.setArc u v (o x)))
    (hc : Measurable (fun x => (o x).isNone)) :
    Measurable (fun x => incUpdate (ds x) u v (o x)) := by
  have hcU : Measurable (fun x => if (o x).isNone = true then 2 else 1) :=
    meas_cf (fun b : Bool => if b = true then 2 else 1) hc
  simp only [incUpdate_eq']
  refine Measurable.ite (mset_cf (fun p : Fin n → Option (Fin n) => p v ≠ some u)
    (meas_ds_par.comp hds)) ?_ ?_
  · exact meas_run_mk (meas_ds_mk hG (meas_ds_src.comp hds) (meas_ds_d.comp hds)
      (meas_ds_par.comp hds) (meas_ds_valid.comp hds) (meas_ds_heap.comp hds))
      (measurable_const.add hcU) measurable_const measurable_const
  · have hb : Measurable (fun x => (subtree (ds x).src (ds x).par v,
        fun y => ((ds x).graph.setArc u v (o x)).inList y)) :=
      (meas_cf (fun q : Fin n × (Fin n → Option (Fin n)) => subtree q.1 q.2 v)
        ((meas_ds_src.comp hds).prodMk (meas_ds_par.comp hds))).prodMk (meas_inList.comp hG)
    refine meas_fibers _ hb _ (fun q => ?_)
    obtain ⟨A, L⟩ := q
    refine ⟨fun x => tailF A (1 + A.card + A.card + (if (o x).isNone then 2 else 1) + A.card)
        (bndF A L (ds1F A ((ds x).graph.setArc u v (o x)) (ds x))), ?_, fun x hx => ?_⟩
    · have hc1 : Measurable (fun x => 1 + A.card + A.card + (if (o x).isNone then 2 else 1) +
          A.card) := meas_cf (fun b : Bool => 1 + A.card + A.card + (if b then 2 else 1) + A.card) hc
      have hB : Measurable (fun x => bndF A L (ds1F A ((ds x).graph.setArc u v (o x)) (ds x))) :=
        (meas_bndF A L).comp ((meas_ds1F A).comp (hG.prodMk hds))
      have key := (meas_tailF A).comp (hc1.prodMk hB)
      exact key
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rfl

theorem mset_wt_none (u v : Fin n) {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) : MeasurableSet {x | (G x).wt u v = none} :=
  mset_factor (fun x => adj (G x)) (meas_adj.comp hG) (fun x => (G x).wt u v = none)
    (fun a b h => by rw [← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none,
      adj_eq h])

theorem meas_apply_insert (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {w : X → ℝ≥0} (hds : Measurable ds) (hw : Measurable w) :
    Measurable (fun x => applyUpdate (ds x) (.insert u v (w x))) := by
  simp only [applyUpdate]
  exact Measurable.ite ((MeasurableSet.const _).inter (mset_wt_none u v (meas_ds_graph.comp hds)))
    ((meas_decUpdate u v true).comp (hds.prodMk hw))
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_apply_delete (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    (hds : Measurable ds) :
    Measurable (fun x => applyUpdate (ds x) (.delete u v)) := by
  simp only [applyUpdate]
  have hs : MeasurableSet {x | ((ds x).graph.wt u v).isSome = true} :=
    mset_cf (fun G : Fin n → Fin n → Bool => G u v = true) (meas_adj.comp (meas_ds_graph.comp hds))
  exact Measurable.ite hs
    (meas_incUpdate u v hds (meas_setArc_none (meas_ds_graph.comp hds) u v) measurable_const)
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_apply_reweight (u v : Fin n) {X : Type*} [MeasurableSpace X] {ds : X → DS n}
    {w : X → ℝ≥0} (hds : Measurable ds) (hw : Measurable w) :
    Measurable (fun x => applyUpdate (ds x) (.reweight u v (w x))) := by
  have heq : (fun x => applyUpdate (ds x) (.reweight u v (w x))) = fun x =>
      if ((ds x).graph.wt u v).isSome = true then
        (if ((w x : ℝ≥0∞) ≤ (ds x).graph.ewt u v) then decUpdate (ds x) u v (w x) false
          else incUpdate (ds x) u v (some (w x)))
      else (⟨ds x, 1, ∅, ∅⟩ : Run n) := by
    funext x
    rcases h : (ds x).graph.wt u v with _ | w0
    · simp only [applyUpdate, h]; rfl
    · simp only [applyUpdate, h, Option.isSome_some, if_true, WDigraph.ewt, ENNReal.coe_le_coe]
  rw [heq]
  have hs : MeasurableSet {x | ((ds x).graph.wt u v).isSome = true} :=
    mset_cf (fun G : Fin n → Fin n → Bool => G u v = true) (meas_adj.comp (meas_ds_graph.comp hds))
  exact Measurable.ite hs
    (Measurable.ite (measurableSet_le (measurable_coe_nnreal_ennreal.comp hw)
        ((meas_ewt u v).comp (meas_ds_graph.comp hds)))
      ((meas_decUpdate u v false).comp (hds.prodMk hw))
      (meas_incUpdate u v hds (meas_setArc_some (meas_ds_graph.comp hds) hw u v)
        measurable_const))
    (meas_run_mk hds measurable_const measurable_const measurable_const)

theorem meas_initDS (s : Fin n) {X : Type*} [MeasurableSpace X] {G : X → WDigraph n}
    (hG : Measurable G) : Measurable (fun x => initDS (G x) s) := by
  unfold initDS
  have hds0 : Measurable (fun x => (⟨G x, s, Function.update (fun _ => ⊤) s 0, fun _ => none,
      fun _ => true, ((FibHeap.empty : FibHeap n).insert s 0).1⟩ : DS n)) :=
    meas_ds_mk hG measurable_const measurable_const measurable_const measurable_const
      measurable_const
  have hR : Measurable (fun x => relaxLoop false ∅ (n + 1) (⟨G x, s,
      Function.update (fun _ => ⊤) s 0, fun _ => none,
      fun _ => true, ((FibHeap.empty : FibHeap n).insert s 0).1⟩ : DS n) ∅
      ((FibHeap.empty : FibHeap n).insert s 0).2 {s} ∅) :=
    (meas_relaxLoop false ∅ (n + 1)).comp (hds0.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
  exact meas_run_mk (meas_run_ds.comp hR)
    (((meas_run_cost.comp hR).add (meas_numArcs.comp hG)).add_const _)
    (meas_run_processed.comp hR) (meas_run_scanned.comp hR)

end

end ExactDynamicSSSP.ExpectedUpdate.MSAux


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem ewt_sgraph (g : Sample n) (x y : Fin n) :
    g.graph.ewt x y = if (x, y) ∈ g.1 ∧ x ≠ y then ((g.2 (x, y)).toNNReal : ℝ≥0∞) else ⊤ := by
  unfold WDigraph.ewt Sample.graph
  dsimp only
  split_ifs <;> rfl

theorem meas_sgraph : Measurable (fun g : Sample n => g.graph) := by
  rw [meas_graph_iff]; intro x y
  simp only [ewt_sgraph]
  exact Measurable.ite ((measurable_fst (measurableSet_mem_finset (x, y))).inter
    (MeasurableSet.const _))
    (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
      ((measurable_pi_apply (x, y)).comp measurable_snd))) measurable_const

theorem meas_pick : Measurable (fun p : Finset (Fin n × Fin n) × ℝ => pick p.1 p.2) := by
  refine meas_joint (fun (S : Finset (Fin n × Fin n)) (U : ℝ) => pick S U) (fun S => ?_)
    measurable_snd measurable_fst
  unfold pick
  exact meas_cf (fun k : ℕ => S.toList[k]?)
    (Nat.measurable_floor.comp (measurable_id.mul_const _))

abbrev Om' (n : ℕ) := (Sample n × DS n) × ℝ × ℝ

theorem meas_step1 (k : UpdKind) :
    Measurable (fun z : Om' n => (stepSample k z.1.1 z.2.1 z.2.2).1) := by
  have hS : Measurable (fun z : Om' n => z.1.1.1) := measurable_fst.fst.fst
  have hW : Measurable (fun z : Om' n => z.1.1.2) := measurable_fst.fst.snd
  have hν : Measurable (fun z : Om' n => z.2.1) := measurable_snd.fst
  cases k with
  | delete =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (z.1.1.1.erase a, z.1.1.2),
        (meas_cf (fun S : Finset (Fin n × Fin n) => S.erase a) hS).prodMk hW,
        fun z h => by simp [stepSample, h]⟩
  | insert =>
    refine meas_fibers (fun z : Om' n => pick (offDiagPairs n \ z.1.1.1) z.2.2)
      (meas_pick.comp ((meas_cf (fun S : Finset (Fin n × Fin n) => offDiagPairs n \ S) hS).prodMk
        measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (insert a z.1.1.1, Function.update z.1.1.2 a z.2.1),
        (meas_cf (fun S : Finset (Fin n × Fin n) => insert a S) hS).prodMk
          (meas_update_pi hW hν a),
        fun z h => by simp [stepSample, h]⟩
  | resample =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨fun z => z.1.1, measurable_fst.fst, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => (z.1.1.1, Function.update z.1.1.2 a z.2.1),
        hS.prodMk (meas_update_pi hW hν a), fun z h => by simp [stepSample, h]⟩

theorem meas_step2 (k : UpdKind) {Y : Type*} [MeasurableSpace Y] (φ0 : Om' n → Y)
    (hφ0 : Measurable φ0) (Φ : Run n → Y) (hΦ : Measurable Φ) :
    Measurable (fun z : Om' n => Option.elim (stepSample k z.1.1 z.2.1 z.2.2).2.1 (φ0 z)
      (fun u => Φ (applyUpdate z.1.2 u))) := by
  have hS : Measurable (fun z : Om' n => z.1.1.1) := measurable_fst.fst.fst
  have hD : Measurable (fun z : Om' n => z.1.2) := measurable_fst.snd
  have hν : Measurable (fun z : Om' n => (z.2.1).toNNReal) :=
    measurable_real_toNNReal.comp measurable_snd.fst
  cases k with
  | delete =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.delete a.1 a.2)),
        hΦ.comp (meas_apply_delete a.1 a.2 hD), fun z h => by simp [stepSample, h]⟩
  | insert =>
    refine meas_fibers (fun z : Om' n => pick (offDiagPairs n \ z.1.1.1) z.2.2)
      (meas_pick.comp ((meas_cf (fun S : Finset (Fin n × Fin n) => offDiagPairs n \ S) hS).prodMk
        measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.insert a.1 a.2 (z.2.1).toNNReal)),
        hΦ.comp (meas_apply_insert a.1 a.2 hD hν), fun z h => by simp [stepSample, h]⟩
  | resample =>
    refine meas_fibers (fun z : Om' n => pick z.1.1.1 z.2.2)
      (meas_pick.comp (hS.prodMk measurable_snd.snd)) _ (fun b => ?_)
    cases b with
    | none => exact ⟨φ0, hφ0, fun z h => by simp [stepSample, h]⟩
    | some a =>
      exact ⟨fun z => Φ (applyUpdate z.1.2 (.reweight a.1 a.2 (z.2.1).toNNReal)),
        hΦ.comp (meas_apply_reweight a.1 a.2 hD hν), fun z h => by simp [stepSample, h]⟩

theorem meas_procState (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) :
    ∀ t, Measurable (fun ω : Omega n H => procState s ops H ω t)
  | 0 => by
    simp only [procState]
    exact measurable_fst.prodMk (meas_run_ds.comp (meas_initDS s (meas_sgraph.comp measurable_fst)))
  | t + 1 => by
    by_cases ht : t < H
    · have e : (fun ω : Omega n H => procState s ops H ω (t + 1)) = fun ω =>
          ((stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩) (ω.2.2 ⟨t, ht⟩)).1,
           Option.elim (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
             (ω.2.2 ⟨t, ht⟩)).2.1 (procState s ops H ω t).2
             (fun u => (applyUpdate (procState s ops H ω t).2 u).ds)) := by
        funext ω
        rw [procState, dif_pos ht]
        dsimp only
        rcases (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
          (ω.2.2 ⟨t, ht⟩)).2.1 with _ | u <;> rfl
      rw [e]
      have hZ : Measurable (fun ω : Omega n H =>
          (procState s ops H ω t, ω.2.1 ⟨t, ht⟩, ω.2.2 ⟨t, ht⟩)) :=
        (meas_procState s ops H t).prodMk (((measurable_pi_apply _).comp measurable_snd.fst).prodMk
          ((measurable_pi_apply _).comp measurable_snd.snd))
      have h1 := (meas_step1 (ops t)).comp hZ
      have h2 := (meas_step2 (ops t) (fun z : Om' n => z.1.2) measurable_fst.snd Run.ds
        meas_run_ds).comp hZ
      exact h1.prodMk h2
    · have e : (fun ω : Omega n H => procState s ops H ω (t + 1)) =
          fun ω => procState s ops H ω t := by
        funext ω; rw [procState, dif_neg ht]
      rw [e]; exact meas_procState s ops H t

end ExactDynamicSSSP.ExpectedUpdate.MSAux



open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem wdigraph_ext {G G' : WDigraph n} (h : ∀ x y, G.wt x y = G'.wt x y) : G = G' := by
  cases G; cases G'; congr; funext x y; exact h x y

theorem foldl_inv {α β : Type*} (F : α → β → α) (P : α → Prop) (h : ∀ a b, P a → P (F a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl F a)
  | [], _, ha => ha
  | b :: l, a, ha => foldl_inv F P h l (F a b) (h a b ha)

theorem relaxArc_graph (allowed : Bool) (x y : Fin n)
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) :
    (relaxArc allowed x y acc).1.graph = acc.1.graph := by
  unfold relaxArc; dsimp only; split_ifs <;> rfl

theorem relaxLoop_graph (inc : Bool) (A : Finset (Fin n)) : ∀ (fuel : ℕ) (ds : DS n)
    (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
    (relaxLoop inc A fuel ds S c P E).ds.graph = ds.graph
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ds, S, c, P, E => by
    rw [relaxLoop]
    split
    · rfl
    · rw [relaxLoop_graph]
      exact foldl_inv _ (fun acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n) =>
        acc.1.graph = ds.graph)
        (fun acc y h => by rw [relaxArc_graph]; exact h) _ _ rfl

theorem initDS_graph (G : WDigraph n) (s : Fin n) : (initDS G s).ds.graph = G := by
  unfold initDS
  exact relaxLoop_graph _ _ _ _ _ _ _ _

theorem reach_init (G : WDigraph n) (s : Fin n) : IsReachableState G s (initDS G s).ds :=
  ⟨G, [], rfl, initDS_graph G s⟩

theorem spt_isSPT (G : WDigraph n) (s : Fin n) : IsSPT G s (spt G s) :=
  (reachable_inv G s _ (reach_init G s)).2.2.1

theorem runUpdates_append (ds : DS n) :
    ∀ (us : List (Update n)) (u : Update n),
      runUpdates ds (us ++ [u]) = (applyUpdate (runUpdates ds us) u).ds
  | [], u => rfl
  | v :: us, u => by
    show runUpdates (applyUpdate ds v).ds (us ++ [u]) = _
    rw [runUpdates_append _ us u]; rfl

theorem reachable_step {G : WDigraph n} {s : Fin n} {ds : DS n} (h : IsReachableState G s ds)
    (upd : Update n) (G' : WDigraph n) (hG : (applyUpdate ds upd).ds.graph = G') :
    IsReachableState G' s (applyUpdate ds upd).ds := by
  obtain ⟨G₀, us, rfl, -⟩ := h
  exact ⟨G₀, us ++ [upd], by rw [runUpdates_append], hG⟩

theorem pick_mem {S : Finset (Fin n × Fin n)} {U : ℝ} {a : Fin n × Fin n}
    (h : pick S U = some a) : a ∈ S := by
  unfold pick at h
  exact Finset.mem_toList.1 (List.mem_of_getElem? h)

theorem mem_offDiag {a : Fin n × Fin n} (h : a ∈ offDiagPairs n) : a.1 ≠ a.2 := by
  unfold offDiagPairs at h
  exact (Finset.mem_offDiag.1 h).2.2

theorem sgraph_wt (g : Sample n) (x y : Fin n) :
    g.graph.wt x y = if (x, y) ∈ g.1 ∧ x ≠ y then some (g.2 (x, y)).toNNReal else none := rfl

theorem graph_erase (g : Sample n) (a : Fin n × Fin n) :
    Sample.graph ((g.1.erase a, g.2) : Sample n) = g.graph.setArc a.1 a.2 none := by
  apply wdigraph_ext; intro x y
  rw [sgraph_wt]
  show _ = (if x = a.1 ∧ y = a.2 ∧ a.1 ≠ a.2 then none else g.graph.wt x y)
  rw [sgraph_wt]; dsimp only
  by_cases h : (x, y) = a
  · subst h
    dsimp only at *
    rw [if_neg (fun h => by simp at h)]
    by_cases hne : x = y
    · rw [if_neg (fun h => h.2.2 hne), if_neg (fun h => h.2 hne)]
    · rw [if_pos ⟨rfl, rfl, hne⟩]
  · have h' : ¬ (x = a.1 ∧ y = a.2 ∧ a.1 ≠ a.2) := fun h' => h (Prod.ext h'.1 h'.2.1)
    simp only [Finset.mem_erase, h, h', if_false, ne_eq, not_false_eq_true, true_and]

theorem graph_update (g : Sample n) (a : Fin n × Fin n) (ν : ℝ) (S : Finset (Fin n × Fin n))
    (hS : ∀ e, e ≠ a → (e ∈ S ↔ e ∈ g.1)) (ha : a ∈ S) (hne : a.1 ≠ a.2) :
    Sample.graph ((S, Function.update g.2 a ν) : Sample n) = g.graph.setArc a.1 a.2 (some ν.toNNReal) := by
  apply wdigraph_ext; intro x y
  rw [sgraph_wt]
  show _ = (if x = a.1 ∧ y = a.2 ∧ a.1 ≠ a.2 then some ν.toNNReal else g.graph.wt x y)
  rw [sgraph_wt]; dsimp only
  by_cases h : (x, y) = a
  · subst h
    dsimp only at *
    rw [if_pos ⟨ha, hne⟩, if_pos ⟨rfl, rfl, hne⟩, Function.update_self]
  · have h' : ¬ (x = a.1 ∧ y = a.2 ∧ a.1 ≠ a.2) := fun h' => h (Prod.ext h'.1 h'.2.1)
    simp only [hS _ h, Function.update_of_ne h, h', if_false]

theorem stepSample_arc (k : UpdKind) (g : Sample n) (ν U : ℝ) :
    (stepSample k g ν U).2.2 =
      pick (if k = .insert then offDiagPairs n \ g.1 else g.1) U := by
  cases k <;> simp only [stepSample, reduceCtorEq, if_false, if_true] <;>
    rcases pick _ U with _ | a <;> rfl

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem step_inv (s : Fin n) (k : UpdKind) (g : Sample n) (ν U : ℝ) (ds : DS n)
    (hg : g.1 ⊆ offDiagPairs n) (hds : IsReachableState g.graph s ds) :
    (stepSample k g ν U).1.1 ⊆ offDiagPairs n ∧
    IsReachableState (stepSample k g ν U).1.graph s
      (Option.elim (stepSample k g ν U).2.1 ds (fun u => (applyUpdate ds u).ds)) := by
  obtain ⟨K, -, hE⟩ := update_engine
  cases k with
  | delete =>
    simp only [stepSample]
    rcases hp : pick g.1 U with _ | a
    · exact ⟨hg, hds⟩
    · have ha := pick_mem hp
      have hne := mem_offDiag (hg ha)
      have hv : (g.graph.wt a.1 a.2).isSome := by rw [sgraph_wt, if_pos ⟨ha, hne⟩]; rfl
      have h3 := ((hE n g.graph s ds hds (.delete a.1 a.2)).2.2 (Or.inl ⟨a.1, a.2, rfl, hv⟩)).1
      refine ⟨fun e he => hg (Finset.mem_of_mem_erase he), reachable_step hds _ _ ?_⟩
      rw [h3]; exact (graph_erase g a).symm
  | insert =>
    simp only [stepSample]
    rcases hp : pick (offDiagPairs n \ g.1) U with _ | a
    · exact ⟨hg, hds⟩
    · have ha := Finset.mem_sdiff.1 (pick_mem hp)
      have hne := mem_offDiag ha.1
      have hv : g.graph.wt a.1 a.2 = none := by rw [sgraph_wt, if_neg (fun h => ha.2 h.1)]
      have h2 := ((hE n g.graph s ds hds (.insert a.1 a.2 ν.toNNReal)).2.1
        (Or.inl ⟨a.1, a.2, ν.toNNReal, rfl, hne, hv⟩)).1
      refine ⟨Finset.insert_subset ha.1 hg, reachable_step hds _ _ ?_⟩
      rw [h2]
      exact (graph_update g a ν _ (fun e he => by rw [Finset.mem_insert]; simp [he])
        (Finset.mem_insert_self _ _) hne).symm
  | resample =>
    simp only [stepSample]
    rcases hp : pick g.1 U with _ | a
    · exact ⟨hg, hds⟩
    · have ha := pick_mem hp
      have hne := mem_offDiag (hg ha)
      have hv : g.graph.wt a.1 a.2 = some (g.2 a).toNNReal := by
        rw [sgraph_wt, if_pos ⟨ha, hne⟩]
      have hgr : (applyUpdate ds (.reweight a.1 a.2 ν.toNNReal)).ds.graph =
          g.graph.setArc a.1 a.2 (some ν.toNNReal) := by
        by_cases hw : ν.toNNReal ≤ (g.2 a).toNNReal
        · exact ((hE n g.graph s ds hds _).2.1
            (Or.inr ⟨a.1, a.2, ν.toNNReal, _, rfl, hv, hw⟩)).1
        · exact ((hE n g.graph s ds hds _).2.2
            (Or.inr ⟨a.1, a.2, ν.toNNReal, _, rfl, hv, lt_of_not_ge hw⟩)).1
      refine ⟨hg, reachable_step hds _ _ ?_⟩
      rw [hgr]
      exact (graph_update g a ν _ (fun e _ => Iff.rfl) ha hne).symm


noncomputable def K0 : ℝ := Classical.choose update_engine

theorem K0_pos : 0 < K0 := (Classical.choose_spec update_engine).1

theorem log_two_add_le (hn : 3 ≤ n) {p : ℕ} (hp : p ≤ n) :
    Real.log (2 + (p : ℝ)) ≤ 2 * Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (p : ℝ) ≤ n := by exact_mod_cast hp
  rw [← Real.log_rpow (by linarith)]
  apply Real.log_le_log (by positivity)
  rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * n by rw [Real.rpow_two]; ring]
  nlinarith

theorem cost_basic (hn : 3 ≤ n) (r : Run n)
    (hr : (r.cost : ℝ) ≤ K0 * (1 + (r.scanned.card : ℝ) +
      (r.processed.card : ℝ) * Real.log (2 + (r.processed.card : ℝ))))
    (X Y : ℕ) (hX : r.scanned.card ≤ X) (hY : r.processed.card ≤ Y) :
    (r.cost : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * K0) * (1 + (X : ℝ≥0∞) + ENNReal.ofReal (Real.log n) * (Y : ℝ≥0∞)) := by
  have hpn : r.processed.card ≤ n := by
    simpa using Finset.card_le_univ r.processed
  have hlog := log_two_add_le hn hpn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hK := K0_pos
  have hX' : (r.scanned.card : ℝ) ≤ X := by exact_mod_cast hX
  have hY' : (r.processed.card : ℝ) ≤ Y := by exact_mod_cast hY
  have hp0 : (0 : ℝ) ≤ r.processed.card := by positivity
  have hreal : (r.cost : ℝ) ≤ 2 * K0 * (1 + X + Real.log n * Y) := by
    refine hr.trans ?_
    have h1 : (r.processed.card : ℝ) * Real.log (2 + (r.processed.card : ℝ)) ≤
        2 * (Real.log n * Y) := by
      calc (r.processed.card : ℝ) * Real.log (2 + (r.processed.card : ℝ))
          ≤ (r.processed.card : ℝ) * (2 * Real.log n) := mul_le_mul_of_nonneg_left hlog hp0
        _ ≤ Y * (2 * Real.log n) := mul_le_mul_of_nonneg_right hY' (by linarith)
        _ = 2 * (Real.log n * Y) := by ring
    have hXY : (0 : ℝ) ≤ X := by positivity
    have hLY : 0 ≤ Real.log n * Y := by positivity
    nlinarith
  calc (r.cost : ℝ≥0∞) = ENNReal.ofReal (r.cost : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (2 * K0 * (1 + X + Real.log n * Y)) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hL,
        ENNReal.ofReal_one, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

noncomputable def Phi (s : Fin n) (g : Sample n) (a : Fin n × Fin n) : ℝ≥0∞ :=
  ((subtreeOut g.graph s (spt g.graph s) a + subtreeIn g.graph s (spt g.graph s) a : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (Real.log n) * (subtreeSize s (spt g.graph s) a : ℝ≥0∞)

noncomputable def PhiO (k : UpdKind) (s : Fin n) (g : Sample n) (a : Fin n × Fin n) : ℝ≥0∞ :=
  if k = .insert then 0 else Phi s g a

noncomputable def PhiN (k : UpdKind) (s : Fin n) (g : Sample n) (a : Fin n × Fin n) : ℝ≥0∞ :=
  if k = .delete then 0 else Phi s g a

def Uniq (s : Fin n) (g : Sample n) : Prop := ∀ par, IsSPT g.graph s par → par = spt g.graph s

theorem cost_Phi (hn : 3 ≤ n) (s : Fin n) (g : Sample n) (a : Fin n × Fin n) (r : Run n)
    (hr : (r.cost : ℝ) ≤ K0 * (1 + (r.scanned.card : ℝ) +
      (r.processed.card : ℝ) * Real.log (2 + (r.processed.card : ℝ))))
    (par : Fin n → Option (Fin n)) (hpar : par = spt g.graph s)
    (hX : r.scanned.card ≤ subtreeOut g.graph s par a + subtreeIn g.graph s par a)
    (hY : r.processed.card ≤ subtreeSize s par a) :
    (r.cost : ℝ≥0∞) ≤ ENNReal.ofReal (2 * K0) * (1 + Phi s g a) := by
  subst hpar
  refine (cost_basic hn r hr _ _ hX hY).trans (le_of_eq ?_)
  rw [Phi, add_assoc]

theorem sum_pick (o : Option (Fin n × Fin n)) (F : Fin n × Fin n → ℝ≥0∞) (a : Fin n × Fin n)
    (h : o = some a) : ∑ b, (if o = some b then F b else 0) = F a := by
  subst h
  simp only [Option.some.injEq]
  rw [Finset.sum_ite_eq]; simp

theorem step_cost (hn : 3 ≤ n) (s : Fin n) (k : UpdKind) (g : Sample n) (ν U : ℝ) (ds : DS n)
    (hg : g.1 ⊆ offDiagPairs n) (hds : IsReachableState g.graph s ds)
    (hu : Uniq s g) (hu' : Uniq s (stepSample k g ν U).1) :
    ((Option.elim (stepSample k g ν U).2.1 0 (fun u => (applyUpdate ds u).cost) : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * K0) * (1 + ∑ a, if (stepSample k g ν U).2.2 = some a then
        PhiO k s g a + PhiN k s (stepSample k g ν U).1 a else 0) := by
  have hE := (Classical.choose_spec update_engine).2
  have hpar : ds.par = spt g.graph s := hu _ (reachable_inv g.graph s ds hds).2.2.1
  cases k with
  | delete =>
    rcases hp : pick g.1 U with _ | a
    · simp [stepSample, hp]
    · simp only [stepSample, hp] at hu' ⊢
      have ha := pick_mem hp
      have hne := mem_offDiag (hg ha)
      have hv : (g.graph.wt a.1 a.2).isSome := by rw [sgraph_wt, if_pos ⟨ha, hne⟩]; rfl
      have h0 := hE n g.graph s ds hds (.delete a.1 a.2)
      have h3 := h0.2.2 (Or.inl ⟨a.1, a.2, rfl, hv⟩)
      dsimp only [Option.elim]
      rw [sum_pick _ _ a rfl]
      refine (cost_Phi hn s g a _ h0.1 ds.par hpar h3.2.2 h3.2.1).trans ?_
      simp [PhiO, PhiN]
  | insert =>
    rcases hp : pick (offDiagPairs n \ g.1) U with _ | a
    · simp [stepSample, hp]
    · simp only [stepSample, hp] at hu' ⊢
      have ha := Finset.mem_sdiff.1 (pick_mem hp)
      have hne := mem_offDiag ha.1
      have hv : g.graph.wt a.1 a.2 = none := by rw [sgraph_wt, if_neg (fun h => ha.2 h.1)]
      have h0 := hE n g.graph s ds hds (.insert a.1 a.2 ν.toNNReal)
      have h2 := h0.2.1 (Or.inl ⟨a.1, a.2, ν.toNNReal, rfl, hne, hv⟩)
      have hG' : (Update.insert a.1 a.2 ν.toNNReal).applyTo g.graph =
          Sample.graph ((insert a g.1, Function.update g.2 a ν) : Sample n) :=
        (graph_update g a ν _ (fun e he => by rw [Finset.mem_insert]; simp [he])
          (Finset.mem_insert_self _ _) hne).symm
      have hreach := reachable_step hds _ _ (h2.1.trans hG')
      have hpar' := hu' _ (reachable_inv _ s _ hreach).2.2.1
      dsimp only [Option.elim]
      rw [sum_pick _ _ a rfl]
      rw [hG'] at h2
      refine (cost_Phi hn s _ a _ h0.1 _ hpar' (h2.2.2.2.trans (Nat.le_add_right _ _))
        h2.2.2.1).trans ?_
      simp [PhiO, PhiN]
  | resample =>
    rcases hp : pick g.1 U with _ | a
    · simp [stepSample, hp]
    · simp only [stepSample, hp] at hu' ⊢
      have ha := pick_mem hp
      have hne := mem_offDiag (hg ha)
      have hv : g.graph.wt a.1 a.2 = some (g.2 a).toNNReal := by
        rw [sgraph_wt, if_pos ⟨ha, hne⟩]
      have h0 := hE n g.graph s ds hds (.reweight a.1 a.2 ν.toNNReal)
      have hG' : (Update.reweight a.1 a.2 ν.toNNReal).applyTo g.graph =
          Sample.graph ((g.1, Function.update g.2 a ν) : Sample n) :=
        (graph_update g a ν _ (fun e _ => Iff.rfl) ha hne).symm
      dsimp only [Option.elim]
      rw [sum_pick _ _ a rfl]
      have hsplit : ENNReal.ofReal (2 * K0) * (1 + Phi s g a) ≤
            ENNReal.ofReal (2 * K0) * (1 + (PhiO .resample s g a +
              PhiN .resample s ((g.1, Function.update g.2 a ν) : Sample n) a)) ∧
          ENNReal.ofReal (2 * K0) *
              (1 + Phi s ((g.1, Function.update g.2 a ν) : Sample n) a) ≤
            ENNReal.ofReal (2 * K0) * (1 + (PhiO .resample s g a +
              PhiN .resample s ((g.1, Function.update g.2 a ν) : Sample n) a)) := by
        simp only [PhiO, PhiN, reduceCtorEq, if_false]
        constructor <;> gcongr
        · exact le_self_add
        · exact le_add_self
      by_cases hw : ν.toNNReal ≤ (g.2 a).toNNReal
      · have h2 := h0.2.1 (Or.inr ⟨a.1, a.2, ν.toNNReal, _, rfl, hv, hw⟩)
        have hreach := reachable_step hds _ _ (h2.1.trans hG')
        have hpar' := hu' _ (reachable_inv _ s _ hreach).2.2.1
        rw [hG'] at h2
        exact (cost_Phi hn s _ a _ h0.1 _ hpar' (h2.2.2.2.trans (Nat.le_add_right _ _))
          h2.2.2.1).trans hsplit.2
      · have h3 := h0.2.2 (Or.inr ⟨a.1, a.2, ν.toNNReal, _, rfl, hv, lt_of_not_ge hw⟩)
        exact (cost_Phi hn s g a _ h0.1 ds.par hpar h3.2.2 h3.2.1).trans hsplit.1

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem procState_succ (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) (t : ℕ)
    (ht : t < H) :
    procState s ops H ω (t + 1) =
      ((stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩) (ω.2.2 ⟨t, ht⟩)).1,
       Option.elim (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
         (ω.2.2 ⟨t, ht⟩)).2.1 (procState s ops H ω t).2
         (fun u => (applyUpdate (procState s ops H ω t).2 u).ds)) := by
  rw [procState, dif_pos ht]
  dsimp only
  rcases (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
    (ω.2.2 ⟨t, ht⟩)).2.1 with _ | u <;> rfl

theorem updateWork_eq (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) (t : ℕ)
    (ht : t < H) :
    updateWork s ops H ω t =
      Option.elim (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
        (ω.2.2 ⟨t, ht⟩)).2.1 0 (fun u => (applyUpdate (procState s ops H ω t).2 u).cost) := by
  rw [updateWork, dif_pos ht]
  dsimp only
  rcases (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩)
    (ω.2.2 ⟨t, ht⟩)).2.1 with _ | u <;> rfl

theorem procArc_eq (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) (t : ℕ)
    (ht : t < H) :
    procArc s ops H ω t =
      (stepSample (ops t) (procState s ops H ω t).1 (ω.2.1 ⟨t, ht⟩) (ω.2.2 ⟨t, ht⟩)).2.2 := by
  rw [procArc, dif_pos ht]

theorem inv_all (s : Fin n) (ops : ℕ → UpdKind) (H : ℕ) (ω : Omega n H)
    (h0 : ω.1.1 ⊆ offDiagPairs n) : ∀ t,
    (procState s ops H ω t).1.1 ⊆ offDiagPairs n ∧
      IsReachableState (procState s ops H ω t).1.graph s (procState s ops H ω t).2
  | 0 => ⟨h0, reach_init _ s⟩
  | t + 1 => by
    by_cases ht : t < H
    · rw [procState_succ s ops H ω t ht]
      obtain ⟨h1, h2⟩ := inv_all s ops H ω h0 t
      exact step_inv s (ops t) _ _ _ _ h1 h2
    · rw [procState, dif_neg ht]; exact inv_all s ops H ω h0 t

theorem work_le (hn : 3 ≤ n) (s : Fin n) (ops : ℕ → UpdKind) (t : ℕ) (ω : Omega n (t + 1))
    (h0 : ω.1.1 ⊆ offDiagPairs n)
    (hu : Uniq s (procState s ops (t + 1) ω t).1)
    (hu' : Uniq s (procState s ops (t + 1) ω (t + 1)).1) :
    (updateWork s ops (t + 1) ω t : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * K0) * (1 + ∑ a, if procArc s ops (t + 1) ω t = some a then
        PhiO (ops t) s (procState s ops (t + 1) ω t).1 a +
          PhiN (ops t) s (procState s ops (t + 1) ω (t + 1)).1 a else 0) := by
  have ht : t < t + 1 := Nat.lt_succ_self t
  obtain ⟨h1, h2⟩ := inv_all s ops (t + 1) ω h0 t
  rw [updateWork_eq s ops _ ω t ht, procArc_eq s ops _ ω t ht,
    procState_succ s ops _ ω t ht]
  rw [procState_succ s ops _ ω t ht] at hu'
  exact step_cost hn s (ops t) _ _ _ _ h1 h2 hu hu'


instance instUnifIco (C : ℝ) : IsZeroOrProbabilityMeasure (unifIco C) := by
  unfold unifIco; infer_instance

theorem ae_support (C : ℝ) (j : ℕ) : ∀ᵐ g ∂(gnm n C j), g.1 ∈ arcSetsOfSize n j := by
  rw [ae_iff]
  have hset : {g : Sample n | ¬ g.1 ∈ arcSetsOfSize n j} = (arcSetsOfSize n j)ᶜ ×ˢ Set.univ := by
    ext g; simp
  rw [hset, gnm, Measure.prod_prod]
  rw [← uniformOn_inter_self (Set.toFinite _), Set.inter_compl_self, uniformOn_empty, zero_mul]

theorem ae_uniq (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ) : ∀ᵐ g ∂(gnm n C j), Uniq s g :=
  spt_unique_ae C hC s j


theorem meas_X (s : Fin n) (ops : ℕ → UpdKind) (H t : ℕ) :
    Measurable (fun ω : Omega n H => (procState s ops H ω t).1) :=
  (meas_procState s ops H t).fst

theorem meas_A (s : Fin n) (ops : ℕ → UpdKind) (t : ℕ) :
    Measurable (fun ω : Omega n (t + 1) => procArc s ops (t + 1) ω t) := by
  have ht : t < t + 1 := Nat.lt_succ_self t
  have e : (fun ω : Omega n (t + 1) => procArc s ops (t + 1) ω t) = fun ω =>
      pick ((fun S : Finset (Fin n × Fin n) =>
        if ops t = .insert then offDiagPairs n \ S else S) (procState s ops (t + 1) ω t).1.1)
        (ω.2.2 ⟨t, ht⟩) := by
    funext ω; rw [procArc_eq s ops _ ω t ht, stepSample_arc]
  rw [e]
  exact meas_pick.comp (((measurable_of_countable (fun S : Finset (Fin n × Fin n) =>
        if ops t = .insert then offDiagPairs n \ S else S)).comp (meas_X s ops (t + 1) t).fst).prodMk
    ((measurable_pi_apply (⟨t, ht⟩ : Fin (t + 1))).comp measurable_snd.snd))

theorem meas_spt (s : Fin n) : Measurable (fun g : Sample n => spt g.graph s) :=
  meas_ds_par.comp (meas_run_ds.comp (meas_initDS s meas_sgraph))

theorem outDeg_congr {G G' : WDigraph n} (h : adj G = adj G') (x : Fin n) :
    G.outDeg x = G'.outDeg x := by
  unfold WDigraph.outDeg WDigraph.Adj
  simp_rw [adj_eq h]

theorem inDeg_congr {G G' : WDigraph n} (h : adj G = adj G') (x : Fin n) :
    G.inDeg x = G'.inDeg x := by
  unfold WDigraph.inDeg WDigraph.Adj
  simp_rw [adj_eq h]

theorem meas_Phi (s : Fin n) (a : Fin n × Fin n) : Measurable (fun g : Sample n => Phi s g a) := by
  refine meas_factor (fun g : Sample n => (adj g.graph, spt g.graph s))
    ((meas_adj.comp meas_sgraph).prodMk (meas_spt s)) _ ?_
  intro g g' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold Phi subtreeOut subtreeIn
  rw [h2]
  simp_rw [outDeg_congr h1, inDeg_congr h1]

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem sel_lintegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Sample n)
    (hX : Measurable X) (A : Ω → Option (Fin n × Fin n)) (hA : Measurable A)
    (μ : Measure (Sample n)) (c : ℝ≥0∞)
    (hsel : ∀ a (B : Set (Sample n)), MeasurableSet B →
      P {ω | X ω ∈ B ∧ A ω = some a} = c * μ (B ∩ {g | a ∈ g.1}))
    (Φ : Sample n → Fin n × Fin n → ℝ≥0∞) (hΦ : ∀ a, Measurable (fun g => Φ g a)) :
    ∫⁻ ω, ∑ a, (if A ω = some a then Φ (X ω) a else 0) ∂P =
      c * ∫⁻ g, ∑ a ∈ g.1, Φ g a ∂μ := by
  have hSa : ∀ a, MeasurableSet {ω | A ω = some a} := fun a => hA (measurableSet_singleton _)
  have hTa : ∀ a : Fin n × Fin n, MeasurableSet {g : Sample n | a ∈ g.1} :=
    fun a => measurable_fst (measurableSet_mem_finset a)
  have hterm : ∀ a, ∫⁻ ω, (if A ω = some a then Φ (X ω) a else 0) ∂P =
      c * ∫⁻ g, (if a ∈ g.1 then Φ g a else 0) ∂μ := by
    intro a
    have hmeas : (P.restrict {ω | A ω = some a}).map X = c • μ.restrict {g | a ∈ g.1} := by
      ext B hB
      rw [Measure.map_apply hX hB, Measure.restrict_apply (hX hB), Measure.smul_apply,
        Measure.restrict_apply hB, smul_eq_mul, ← hsel a B hB]
      rfl
    calc ∫⁻ ω, (if A ω = some a then Φ (X ω) a else 0) ∂P
        = ∫⁻ ω, Set.indicator {ω | A ω = some a} (fun ω => Φ (X ω) a) ω ∂P := by
          congr 1; funext ω; simp only [Set.indicator, Set.mem_ofPred_eq]
      _ = ∫⁻ ω in {ω | A ω = some a}, Φ (X ω) a ∂P := lintegral_indicator (hSa a) _
      _ = ∫⁻ g, Φ g a ∂((P.restrict {ω | A ω = some a}).map X) := (lintegral_map (hΦ a) hX).symm
      _ = c * ∫⁻ g in {g | a ∈ g.1}, Φ g a ∂μ := by rw [hmeas, lintegral_smul_measure]; rfl
      _ = c * ∫⁻ g, (if a ∈ g.1 then Φ g a else 0) ∂μ := by
          rw [← lintegral_indicator (hTa a)]
          congr 2; funext g; simp only [Set.indicator, Set.mem_ofPred_eq]
  rw [lintegral_finsetSum _ (fun a _ => (Measurable.ite (hSa a) ((hΦ a).comp hX) measurable_const :
    Measurable (fun ω => if A ω = some a then Φ (X ω) a else 0)))]
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    ← lintegral_finsetSum _ (fun a _ => (Measurable.ite (hTa a) (hΦ a) measurable_const :
      Measurable (fun g : Sample n => if a ∈ g.1 then Φ g a else 0)))]
  congr 1
  apply lintegral_congr
  intro g
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem measure_ext_rect {μ ν : Measure (Sample n)}
    (h : ∀ (S₀ : Finset (Fin n × Fin n)) (W : Set (Fin n × Fin n → ℝ)), MeasurableSet W →
      μ ({S₀} ×ˢ W) = ν ({S₀} ×ˢ W)) : μ = ν := by
  ext B hB
  have hsec : ∀ S₀ : Finset (Fin n × Fin n), MeasurableSet (Prod.mk S₀ ⁻¹' B) :=
    fun S₀ => measurable_prodMk_left hB
  have hdec : B = ⋃ S₀ ∈ (Finset.univ : Finset (Finset (Fin n × Fin n))),
      ({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ (Prod.mk S₀ ⁻¹' B) := by
    ext ⟨S, w⟩; simp
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin n × Fin n))))
      (fun S₀ => ({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ (Prod.mk S₀ ⁻¹' B)) := by
    intro S₁ _ S₂ _ hne
    exact Set.disjoint_prod.2 (Or.inl (Set.disjoint_singleton.2 hne))
  rw [hdec, measure_biUnion_finset hd (fun S₀ _ => (measurableSet_singleton S₀).prod (hsec S₀)),
    measure_biUnion_finset hd (fun S₀ _ => (measurableSet_singleton S₀).prod (hsec S₀))]
  exact Finset.sum_congr rfl fun S₀ _ => h S₀ _ (hsec S₀)

theorem adj_sgraph (g : Sample n) (hg : g.1 ⊆ offDiagPairs n) (e : Fin n × Fin n) :
    g.graph.Adj e.1 e.2 ↔ e ∈ g.1 := by
  unfold WDigraph.Adj
  rw [sgraph_wt]
  constructor
  · intro h
    by_contra hc
    rw [if_neg (fun h' => hc h'.1), Option.isSome_none] at h
    exact Bool.false_ne_true h
  · intro h
    rw [if_pos ⟨h, mem_offDiag (hg h)⟩]; rfl

theorem arcs_eq (g : Sample n) (hg : g.1 ⊆ offDiagPairs n) : g.graph.arcs = g.1 := by
  ext e
  unfold WDigraph.arcs
  rw [Finset.mem_filter, adj_sgraph g hg e]
  simp

theorem sum_Phi (s : Fin n) (g : Sample n) (hg : g.1 ⊆ offDiagPairs n) (hj : 1 ≤ g.1.card) :
    ∑ a ∈ g.1, Phi s g a = ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) +
      Real.log n) * (hop s g x : ℝ≥0∞) := by
  have hA := arcs_eq g hg
  have hnum : g.graph.numArcs = g.1.card := by rw [WDigraph.numArcs, hA]
  have hj' : 1 ≤ g.graph.numArcs := hnum ▸ hj
  obtain ⟨h1, h2, h3⟩ := lemma_6_2 g.graph s (spt g.graph s) (spt_isSPT _ s) hj'
  have hne0 : (g.graph.numArcs : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hneT : (g.graph.numArcs : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (by exact_mod_cast (show g.graph.numArcs ≠ 0 by omega))
  unfold arcAverage at h1 h2 h3
  rw [ENNReal.mul_right_inj hne0 hneT] at h1 h2 h3
  rw [hA] at h1 h2 h3
  have hL : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  unfold Phi
  simp only [Nat.cast_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, h2, h3]
  simp only [hop]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_add (by positivity) hL, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  ring

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}


theorem validOps_mono {m₀ : ℕ} {ops : ℕ → UpdKind} {T t : ℕ} (h : ValidOps n m₀ ops T)
    (ht : t ≤ T) : ValidOps n m₀ ops t :=
  ⟨h.1, fun t' ht' => h.2 t' (lt_of_lt_of_le ht' ht)⟩

theorem edgeCount_le {m₀ : ℕ} {ops : ℕ → UpdKind} :
    ∀ T, ValidOps n m₀ ops T → edgeCount m₀ ops T ≤ numPairs n
  | 0, h => h.1
  | T + 1, h => by
    have ih := edgeCount_le T (validOps_mono h (Nat.le_succ T))
    have hT := h.2 T (Nat.lt_succ_self T)
    cases hk : ops T with
    | delete => simp only [edgeCount, hk]; omega
    | insert => have := hT.1 hk; simp only [edgeCount, hk]; omega
    | resample => simp only [edgeCount, hk]; omega

theorem edgeCount_congr (m₀ : ℕ) (ops ops' : ℕ → UpdKind) :
    ∀ t, (∀ t' < t, ops t' = ops' t') → edgeCount m₀ ops t = edgeCount m₀ ops' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := edgeCount_congr m₀ ops ops' t (fun t' ht' => h t' (by omega))
    simp only [edgeCount, ih, h t (by omega)]

theorem procState_congr (s : Fin n) (ops ops' : ℕ → UpdKind) (H : ℕ) (ω : Omega n H) :
    ∀ t, (∀ t' < t, ops t' = ops' t') → procState s ops H ω t = procState s ops' H ω t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := procState_congr s ops ops' H ω t (fun t' ht' => h t' (by omega))
    by_cases ht : t < H
    · rw [procState_succ s ops H ω t ht, procState_succ s ops' H ω t ht, ih, h t (by omega)]
    · have e1 : procState s ops H ω (t + 1) = procState s ops H ω t := by
        rw [procState, dif_neg ht]
      have e2 : procState s ops' H ω (t + 1) = procState s ops' H ω t := by
        rw [procState, dif_neg ht]
      rw [e1, e2, ih]

theorem stepSample_resample_fst (g : Sample n) (ν U : ℝ) :
    (stepSample .resample g ν U).1.1 = g.1 := by
  simp only [stepSample]
  rcases pick g.1 U with _ | a <;> rfl


theorem hsel_of_rect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Sample n)
    (hX : Measurable X) (A : Ω → Option (Fin n × Fin n)) (hA : Measurable A)
    (μ : Measure (Sample n)) (c : ℝ≥0∞) (hmap : P.map X = μ)
    (hc : ∀ (S₀ : Finset (Fin n × Fin n)) (a : Fin n × Fin n) (W : Set (Fin n × Fin n → ℝ)),
      MeasurableSet W →
      P {ω | (X ω).1 = S₀ ∧ A ω = some a ∧ (X ω).2 ∈ W} =
        c * (if a ∈ S₀ then 1 else 0) * P {ω | (X ω).1 = S₀ ∧ (X ω).2 ∈ W}) :
    ∀ a (B : Set (Sample n)), MeasurableSet B →
      P {ω | X ω ∈ B ∧ A ω = some a} = c * μ (B ∩ {g | a ∈ g.1}) := by
  intro a B hB
  have hTa : MeasurableSet {g : Sample n | a ∈ g.1} :=
    measurable_fst (measurableSet_mem_finset a)
  have key : (P.restrict {ω | A ω = some a}).map X = c • μ.restrict {g | a ∈ g.1} := by
    apply measure_ext_rect
    intro S₀ W hW
    have hR : MeasurableSet (({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ W) :=
      (measurableSet_singleton _).prod hW
    rw [Measure.map_apply hX hR, Measure.restrict_apply (hX hR), Measure.smul_apply,
      Measure.restrict_apply hR, smul_eq_mul]
    have e1 : X ⁻¹' (({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ W) ∩ {ω | A ω = some a} =
        {ω | (X ω).1 = S₀ ∧ A ω = some a ∧ (X ω).2 ∈ W} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      tauto
    have e2 : {ω | (X ω).1 = S₀ ∧ (X ω).2 ∈ W} =
        X ⁻¹' (({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ W) := by
      ext ω; simp
    rw [e1, hc S₀ a W hW, e2, ← Measure.map_apply hX hR, hmap]
    by_cases ha : a ∈ S₀
    · rw [if_pos ha, mul_one]
      congr 2
      ext g
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨h, h.1 ▸ ha⟩
      · intro h; exact h.1
    · rw [if_neg ha, mul_zero, zero_mul]
      have : ({S₀} : Set (Finset (Fin n × Fin n))) ×ˢ W ∩ {g | a ∈ g.1} = ∅ := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, -⟩, h2⟩
        exact ha (h1 ▸ h2)
      rw [this, measure_empty, mul_zero]
  have this : ((P.restrict {ω | A ω = some a}).map X) B = (c • μ.restrict {g | a ∈ g.1}) B := by
    rw [key]
  rw [Measure.map_apply hX hB, Measure.restrict_apply (hX hB), Measure.smul_apply,
    Measure.restrict_apply hB, smul_eq_mul] at this
  rw [← this]
  rfl

theorem term_val (C : ℝ) (s : Fin n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Sample n) (hX : Measurable X) (A : Ω → Option (Fin n × Fin n)) (hA : Measurable A)
    (j : ℕ) (hj : 1 ≤ j)
    (hsel : ∀ a (B : Set (Sample n)), MeasurableSet B →
      P {ω | X ω ∈ B ∧ A ω = some a} = (j : ℝ≥0∞)⁻¹ * gnm n C j (B ∩ {g | a ∈ g.1})) :
    ∫⁻ ω, ∑ a, (if A ω = some a then Phi s (X ω) a else 0) ∂P = costFunctional n C s j := by
  rw [sel_lintegral P X hX A hA _ _ hsel _ (fun a => meas_Phi s a), costFunctional]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_support C j] with g hg
  exact sum_Phi s g hg.1 (by rw [hg.2]; exact hj)

theorem meas_PhiO (k : UpdKind) (s : Fin n) (a : Fin n × Fin n) :
    Measurable (fun g : Sample n => PhiO k s g a) := by
  unfold PhiO; split_ifs
  · exact measurable_const
  · exact meas_Phi s a

theorem meas_PhiN (k : UpdKind) (s : Fin n) (a : Fin n × Fin n) :
    Measurable (fun g : Sample n => PhiN k s g a) := by
  unfold PhiN; split_ifs
  · exact measurable_const
  · exact meas_Phi s a

theorem split_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Fin n) (k : UpdKind)
    (A : Ω → Option (Fin n × Fin n)) (hA : Measurable A) (Xo Xn : Ω → Sample n)
    (hXo : Measurable Xo) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ∫⁻ ω, c * (1 + ∑ a, if A ω = some a then PhiO k s (Xo ω) a + PhiN k s (Xn ω) a else 0) ∂P =
      c * (P Set.univ + ∫⁻ ω, ∑ a, (if A ω = some a then PhiO k s (Xo ω) a else 0) ∂P +
        ∫⁻ ω, ∑ a, (if A ω = some a then PhiN k s (Xn ω) a else 0) ∂P) := by
  rw [lintegral_const_mul' _ _ hc]
  congr 1
  have hpt : ∀ ω, (1 + ∑ a, if A ω = some a then PhiO k s (Xo ω) a + PhiN k s (Xn ω) a else 0) =
      (1 + ∑ a, (if A ω = some a then PhiO k s (Xo ω) a else 0)) +
        ∑ a, (if A ω = some a then PhiN k s (Xn ω) a else 0) := by
    intro ω
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  simp_rw [hpt]
  have hF : Measurable (fun ω => ∑ a, (if A ω = some a then PhiO k s (Xo ω) a else 0)) :=
    Finset.measurable_sum _ (fun a _ => Measurable.ite (hA (measurableSet_singleton _))
      ((meas_PhiO k s a).comp hXo) measurable_const)
  refine (lintegral_add_left (measurable_const.add hF) _).trans ?_
  congr 1
  refine (lintegral_add_left measurable_const _).trans ?_
  rw [lintegral_const, one_mul]

theorem procMeasure_univ_le (C : ℝ) (m₀ H : ℕ) (s : Fin n) (ops : ℕ → UpdKind) (t : ℕ)
    (j : ℕ) (hmap : (procMeasure n C m₀ H).map (fun ω => (procState s ops H ω t).1) = gnm n C j) :
    procMeasure n C m₀ H Set.univ ≤ 1 := by
  have h : ((procMeasure n C m₀ H).map (fun ω => (procState s ops H ω t).1)) Set.univ =
      gnm n C j Set.univ := by rw [hmap]
  rw [Measure.map_apply (meas_X s ops H t) MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, gnm, ← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
  calc uniformOn (arcSetsOfSize n j) Set.univ * ∏ i, unifIco C Set.univ ≤ 1 * 1 :=
        mul_le_mul' prob_le_one (Finset.prod_le_one' fun i _ => prob_le_one)
    _ = 1 := one_mul 1

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem mem_Jset {m j : ℕ} (hj : j = m ∨ j = m + 1) (h1 : 1 ≤ j) (h2 : j ≤ numPairs n) :
    j ∈ Jset n m := by
  unfold Jset
  rw [Finset.mem_filter]
  refine ⟨?_, h1, h2⟩
  rcases hj with rfl | rfl <;> simp

theorem main7 (C : ℝ) (hC : 0 < C) (hn : 3 ≤ n) (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind)
    (t : ℕ) (hv : ValidOps n m₀ ops (t + 1)) :
    expectedWork n C s m₀ ops t ≤
      ENNReal.ofReal (4 * K0) *
        (1 + ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j) := by
  have ht : t < t + 1 := Nat.lt_succ_self t
  obtain ⟨ha, hb, hc⟩ := lemma_6_1 hn C hC s m₀ ops (t + 1)
  have hvt : ValidOps n m₀ ops t := validOps_mono hv (Nat.le_succ t)
  have hmapO := ha t (Nat.le_succ t) hvt
  have hmapN := ha (t + 1) le_rfl hv
  have hmap0 := ha 0 (Nat.zero_le _) (validOps_mono hv (Nat.zero_le _))
  have hXo := meas_X s ops (t + 1) t
  have hXn := meas_X s ops (t + 1) (t + 1)
  have hA := meas_A s ops t
  have hae : ∀ᵐ ω ∂(procMeasure n C m₀ (t + 1)), ω.1.1 ⊆ offDiagPairs n ∧
      Uniq s (procState s ops (t + 1) ω t).1 ∧ Uniq s (procState s ops (t + 1) ω (t + 1)).1 := by
    have h0 : ∀ᵐ ω ∂(procMeasure n C m₀ (t + 1)),
        (procState s ops (t + 1) ω 0).1.1 ∈ arcSetsOfSize n m₀ :=
      ae_of_ae_map (meas_X s ops (t + 1) 0).aemeasurable (by rw [hmap0]; exact ae_support C m₀)
    have h1 : ∀ᵐ ω ∂(procMeasure n C m₀ (t + 1)), Uniq s (procState s ops (t + 1) ω t).1 :=
      ae_of_ae_map hXo.aemeasurable (by rw [hmapO]; exact ae_uniq C hC s _)
    have h2 : ∀ᵐ ω ∂(procMeasure n C m₀ (t + 1)), Uniq s (procState s ops (t + 1) ω (t + 1)).1 :=
      ae_of_ae_map hXn.aemeasurable (by rw [hmapN]; exact ae_uniq C hC s _)
    filter_upwards [h0, h1, h2] with ω h0 h1 h2
    exact ⟨h0.1, h1, h2⟩
  have hK : ENNReal.ofReal (2 * K0) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle := (lintegral_mono_ae (hae.mono fun ω h => work_le hn s ops t ω h.1 h.2.1 h.2.2)).trans
    (le_of_eq (split_int (procMeasure n C m₀ (t + 1)) s (ops t) _ hA _
      (fun ω => (procState s ops (t + 1) ω (t + 1)).1) hXo _ hK))
  have hPu : procMeasure n C m₀ (t + 1) Set.univ ≤ 1 :=
    procMeasure_univ_le C m₀ (t + 1) s ops t _ hmapO
  have hmN := edgeCount_le t hvt
  have hvt' := hv.2 t ht
  have h42 : ENNReal.ofReal (2 * K0) * 2 = ENNReal.ofReal (4 * K0) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by linarith [K0_pos])]; ring_nf
  refine (show expectedWork n C s m₀ ops t ≤ _ from hle).trans ?_
  rw [← h42, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  set m := edgeCount m₀ ops t with hm
  cases hk : ops t with
  | delete =>
    have hm1 : 1 ≤ m := hvt'.2 (by rw [hk]; decide)
    have hTN : ∫⁻ ω, ∑ a, (if procArc s ops (t + 1) ω t = some a then
        PhiN .delete s (procState s ops (t + 1) ω (t + 1)).1 a else 0) ∂(procMeasure n C m₀ (t + 1))
        = 0 := by simp [PhiN]
    have eO : ∀ g a, PhiO .delete s g a = Phi s g a := by intro g a; simp [PhiO]
    let ops' : ℕ → UpdKind := Function.update ops t .resample
    have hagree : ∀ t' < t, ops t' = ops' t' :=
      fun t' h => (Function.update_of_ne (ne_of_lt h) _ _).symm
    have hpsEq : ∀ ω, procState s ops' (t + 1) ω t = procState s ops (t + 1) ω t :=
      fun ω => (procState_congr s ops ops' (t + 1) ω t hagree).symm
    have hecEq : edgeCount m₀ ops' t = m := (edgeCount_congr m₀ ops ops' t hagree).symm
    have hops't : ops' t = .resample := Function.update_self _ _ _
    have harcEq : ∀ ω, procArc s ops' (t + 1) ω t = procArc s ops (t + 1) ω t := by
      intro ω
      rw [procArc_eq s ops' _ ω t ht, procArc_eq s ops _ ω t ht, stepSample_arc, stepSample_arc,
        hpsEq, hops't, hk]
      rfl
    have hv' : ValidOps n m₀ ops' (t + 1) := by
      refine ⟨hv.1, fun t' ht' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
      · rw [← hagree t' h, ← edgeCount_congr m₀ ops ops' t' (fun t'' h'' => hagree t'' (by omega))]
        exact hv.2 t' ht'
      · subst h
        rw [hops't, hecEq]
        exact ⟨fun h => absurd h (by decide), fun _ => hm1⟩
    have hc' := (lemma_6_1 hn C hC s m₀ ops' (t + 1)).2.2 t ht hv' hops't
    have hsel := hsel_of_rect (procMeasure n C m₀ (t + 1)) _ hXo _ hA (gnm n C m)
      (m : ℝ≥0∞)⁻¹ hmapO (fun S₀ a W hW => by
        have := (hc' S₀ a W hW).1
        simp only [hpsEq, harcEq, hecEq] at this
        exact this)
    have hTO := term_val C s (procMeasure n C m₀ (t + 1)) _ hXo _ hA m hm1 hsel
    simp_rw [eO]
    rw [hTO, hTN, add_zero]
    have hmem : m ∈ Jset n m := mem_Jset (Or.inl rfl) hm1 hmN
    calc procMeasure n C m₀ (t + 1) Set.univ + costFunctional n C s m
        ≤ 1 + ∑ j ∈ Jset n m, costFunctional n C s j :=
          add_le_add hPu (Finset.single_le_sum (fun _ _ => zero_le) hmem)
      _ ≤ 2 * (1 + ∑ j ∈ Jset n m, costFunctional n C s j) := by
          rw [two_mul]; exact le_add_self
  | insert =>
    have hmN' : m < numPairs n := hvt'.1 hk
    have hTO : ∫⁻ ω, ∑ a, (if procArc s ops (t + 1) ω t = some a then
        PhiO .insert s (procState s ops (t + 1) ω t).1 a else 0) ∂(procMeasure n C m₀ (t + 1))
        = 0 := by simp [PhiO]
    have eN : ∀ g a, PhiN .insert s g a = Phi s g a := by intro g a; simp [PhiN]
    have hsel := hb t ht hv hk
    have hTN := term_val C s (procMeasure n C m₀ (t + 1)) _ hXn _ hA (m + 1) (by omega)
      (fun a B hB => hsel B hB a)
    simp_rw [eN]
    rw [hTO, hTN, add_zero]
    have hmem : m + 1 ∈ Jset n m := mem_Jset (Or.inr rfl) (by omega) hmN'
    calc procMeasure n C m₀ (t + 1) Set.univ + costFunctional n C s (m + 1)
        ≤ 1 + ∑ j ∈ Jset n m, costFunctional n C s j :=
          add_le_add hPu (Finset.single_le_sum (fun _ _ => zero_le) hmem)
      _ ≤ 2 * (1 + ∑ j ∈ Jset n m, costFunctional n C s j) := by
          rw [two_mul]; exact le_add_self
  | resample =>
    have hm1 : 1 ≤ m := hvt'.2 (by rw [hk]; decide)
    have eO : ∀ g a, PhiO .resample s g a = Phi s g a := by intro g a; simp [PhiO]
    have eN : ∀ g a, PhiN .resample s g a = Phi s g a := by intro g a; simp [PhiN]
    have hcc := hc t ht hv hk
    have hselO := hsel_of_rect (procMeasure n C m₀ (t + 1)) _ hXo _ hA (gnm n C m)
      (m : ℝ≥0∞)⁻¹ hmapO (fun S₀ a W hW => (hcc S₀ a W hW).1)
    have hfst : ∀ ω, (procState s ops (t + 1) ω (t + 1)).1.1 = (procState s ops (t + 1) ω t).1.1 := by
      intro ω
      rw [procState_succ s ops _ ω t ht]
      dsimp only
      rw [hk]
      exact stepSample_resample_fst _ _ _
    have hecN : edgeCount m₀ ops (t + 1) = m := by simp only [edgeCount, hk, hm]
    rw [hecN] at hmapN
    have hselN := hsel_of_rect (procMeasure n C m₀ (t + 1)) _ hXn _ hA (gnm n C m)
      (m : ℝ≥0∞)⁻¹ hmapN (fun S₀ a W hW => by
        have := (hcc S₀ a W hW).2
        simp only [← hfst] at this
        exact this)
    have hTO := term_val C s (procMeasure n C m₀ (t + 1)) _ hXo _ hA m hm1 hselO
    have hTN := term_val C s (procMeasure n C m₀ (t + 1)) _ hXn _ hA m hm1 hselN
    simp_rw [eO, eN]
    rw [hTO, hTN]
    have hmem : m ∈ Jset n m := mem_Jset (Or.inl rfl) hm1 hmN
    have hle1 := Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ costFunctional n C s j)) hmem
    calc procMeasure n C m₀ (t + 1) Set.univ + costFunctional n C s m + costFunctional n C s m
        ≤ 1 + (∑ j ∈ Jset n m, costFunctional n C s j) + ∑ j ∈ Jset n m, costFunctional n C s j :=
          add_le_add (add_le_add hPu hle1) hle1
      _ ≤ 2 * (1 + ∑ j ∈ Jset n m, costFunctional n C s j) := by
          rw [two_mul]
          exact add_le_add le_rfl (le_add_self : (∑ j ∈ Jset n m, costFunctional n C s j) ≤
            1 + ∑ j ∈ Jset n m, costFunctional n C s j)

end ExactDynamicSSSP.ExpectedUpdate.L63


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.MSAux

variable {n : ℕ}

theorem sum_outDeg (G : WDigraph n) : ∑ x, G.outDeg x = G.numArcs := by
  unfold WDigraph.numArcs WDigraph.arcs WDigraph.outDeg
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.card_filter _ _

theorem sum_inDeg (G : WDigraph n) : ∑ x, G.inDeg x = G.numArcs := by
  unfold WDigraph.numArcs WDigraph.arcs WDigraph.inDeg
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun x _ => Finset.card_filter _ _

theorem pt_hop (s : Fin n) (g : Sample n) (j : ℕ) (hg : g.1 ∈ arcSetsOfSize n j) :
    ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n) *
        (hop s g x : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * j + n * Real.log n) * (hopMax s g : ℝ≥0∞) := by
  have hnum : g.graph.numArcs = j := by rw [WDigraph.numArcs, arcs_eq g hg.1, hg.2]
  have hL : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  calc ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n) *
        (hop s g x : ℝ≥0∞)
      ≤ ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n) *
        (hopMax s g : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro x _
        gcongr
        exact Finset.le_sup (f := hop s g) (Finset.mem_univ x)
    _ = ENNReal.ofReal (∑ x, ((((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n))) *
        (hopMax s g : ℝ≥0∞) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun x _ => by positivity)]
    _ = ENNReal.ofReal (2 * j + n * Real.log n) * (hopMax s g : ℝ≥0∞) := by
        congr 2
        rw [Finset.sum_add_distrib, ← Nat.cast_sum, Finset.sum_add_distrib, sum_outDeg,
          sum_inDeg, hnum]
        simp; ring

theorem cost_le_hop (C : ℝ) (s : Fin n) (m j : ℕ) (hm : 1 ≤ m) (hj : m ≤ j) :
    costFunctional n C s j ≤
      2 * ENNReal.ofReal (1 + n * Real.log n / m) *
        ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) := by
  have hL : 0 ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmj : (m : ℝ) ≤ j := by exact_mod_cast hj
  unfold costFunctional
  calc (j : ℝ≥0∞)⁻¹ * ∫⁻ g, ∑ x, ENNReal.ofReal
        (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n) * (hop s g x : ℝ≥0∞) ∂gnm n C j
      ≤ (j : ℝ≥0∞)⁻¹ * ∫⁻ g, ENNReal.ofReal (2 * j + n * Real.log n) * (hopMax s g : ℝ≥0∞)
          ∂gnm n C j := by
        gcongr ?_ * ?_
        · exact le_rfl
        · apply lintegral_mono_ae
          filter_upwards [ae_support C j] with g hg
          exact pt_hop s g j hg
    _ = ((j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * j + n * Real.log n)) *
          ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂gnm n C j := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ 2 * ENNReal.ofReal (1 + n * Real.log n / m) * ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂gnm n C j := by
        gcongr ?_ * _
        rw [← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_inv_of_pos hjpos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (j : ℝ)⁻¹ * (2 * j + n * Real.log n) = 2 + n * Real.log n / j := by
          field_simp
        rw [h1]
        have h2 : n * Real.log n / j ≤ n * Real.log n / m :=
          div_le_div_of_nonneg_left (by positivity) hmpos hmj
        have h3 : 0 ≤ n * Real.log n / m := by positivity
        linarith

theorem sumJ_le (C : ℝ) (s : Fin n) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Jset n m, costFunctional n C s j ≤
      4 * (ENNReal.ofReal (1 + n * Real.log n / m) *
        (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j))) := by
  have hcard : (Jset n m).card ≤ 2 := by
    unfold Jset
    refine (Finset.card_filter_le _ _).trans ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc ∑ j ∈ Jset n m, costFunctional n C s j
      ≤ ∑ j ∈ Jset n m, 2 * ENNReal.ofReal (1 + n * Real.log n / m) *
          (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j = m ∨ j = m + 1 := by
          unfold Jset at hj; rw [Finset.mem_filter] at hj; simpa using hj.1
        refine (cost_le_hop C s m j hm (by omega)).trans ?_
        gcongr
        exact Finset.le_sup (f := fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)) hj
    _ = (Jset n m).card * (2 * ENNReal.ofReal (1 + n * Real.log n / m) *
          (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * ENNReal.ofReal (1 + n * Real.log n / m) *
          (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j))) := by
        gcongr
        exact_mod_cast hcard
    _ = _ := by ring

end ExactDynamicSSSP.ExpectedUpdate.L63

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        expectedWork n C s m₀ ops t ≤
            ENNReal.ofReal K * (1 + ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j) ∧
        (1 ≤ edgeCount m₀ ops t →
          expectedWork n C s m₀ ops t ≤
            ENNReal.ofReal K * (1 + ENNReal.ofReal (1 + n * Real.log n / edgeCount m₀ ops t) *
              (Jset n (edgeCount m₀ ops t)).sup
                (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)))) := by
  have hK0 := ExactDynamicSSSP.ExpectedUpdate.L63.K0_pos
  refine ⟨16 * ExactDynamicSSSP.ExpectedUpdate.L63.K0, by linarith, 0,
    fun n _ hn s m₀ ops t hv => ?_⟩
  have h7 := ExactDynamicSSSP.ExpectedUpdate.L63.main7 C hC hn s m₀ ops t hv
  refine ⟨h7.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl), fun hm => ?_⟩
  refine h7.trans ?_
  have hS := ExactDynamicSSSP.ExpectedUpdate.L63.sumJ_le C s (edgeCount m₀ ops t) hm
  set Q := ENNReal.ofReal (1 + n * Real.log n / edgeCount m₀ ops t) *
    (Jset n (edgeCount m₀ ops t)).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j))
  have h16 : ENNReal.ofReal (16 * ExactDynamicSSSP.ExpectedUpdate.L63.K0) =
      ENNReal.ofReal (4 * ExactDynamicSSSP.ExpectedUpdate.L63.K0) * 4 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by linarith)]; ring_nf
  rw [h16, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  calc 1 + ∑ j ∈ Jset n (edgeCount m₀ ops t), costFunctional n C s j ≤ 1 + 4 * Q :=
        add_le_add le_rfl hS
    _ ≤ 4 * (1 + Q) := by
        rw [mul_add, mul_one]
        exact add_le_add (by norm_num) le_rfl

